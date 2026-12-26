"""Verify the tent certificate with rational polynomial bounds and backward walk counts."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import factorial
from pathlib import Path

CERT = Path(__file__).resolve().parents[1]/"certificates"/"tents.json"
S = 10**32
D = 512
START = (364,32)


def need(test, label):
    if not test:
        raise ValueError(label)


def arctan_bounds(k):
    # Twenty-six terms end with a negative term. The next term bounds the error.
    a = sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(26))
    return a, a+Q(1,53*k**53)


def pi_floor():
    a,b = arctan_bounds(5)
    c,d = arctan_bounds(239)
    lo,hi = 16*a-4*d,16*b-4*c
    need(3 < lo < hi < Q(22,7), "Machin bounds")
    need(int(S*lo) == int(S*hi), "Unique truncation")
    need(Q(22,7)**50*S < factorial(50), "Taylor remainder")
    return int(S*lo)


P = pi_floor()


def trig(t):
    """A pair of integers bracketing S times the sine in turns."""
    v = Q(t) % 1
    if v > Q(1,2):
        v -= 1
    x = (2*P*v.numerator)//v.denominator
    term = total = x
    for j in range(1,25):
        term = (-term*x*x)//(S*S*(2*j)*(2*j+1))
        total += term
    # Error per term below 2 units. Sum < 48, input < 2, tail < 1.
    return total-52, total+52


def roots(d):
    scale=d["root_scale"]
    need(type(scale) is int and scale==10**15,"root scale")
    nums=d["left_numerators"]
    need(isinstance(nums,list) and len(nums)==2 and all(type(n) is int for n in nums),"root data")
    a,b,c,e=[Q(m+i,scale) for m in nums for i in (0,1)]
    need(Q(1,3)<a<b<Q(1,2) and Q(7,10)<2*a<2*b<c<e<Q(3,4),"root brackets")
    for t,positive in ((a,True),(b,False),(c,False),(e,True)):
        u,v = trig(5*t/4)
        w,x = trig(t)
        y,z = trig(2*t)
        need(4*u-3*x-z>0 if positive else 4*v-3*w-y<0, "root sign")
    need(Q(201902,100000)<c/b<e/a<Q(201903,100000),"gap ratio")
    return c/b,e/a


def band(tree):
    need(isinstance(tree,str) and 1<=len(tree)<=5000,"subdivision size")
    pending=[(Q(7,4),Q(89,20),Q(19,250),Q(11,125),0)]
    uppers=[]
    for step in tree:
        need(pending and step in ".Hu", "subdivision syntax")
        a,b,c,d,depth=pending.pop()
        need(depth<=30,"subdivision depth")
        h,u=(a+b)/2,(c+d)/2
        if step=="H":
            pending.extend([(h,b,c,d,depth+1),(a,h,c,d,depth+1)])
        elif step=="u":
            pending.extend([(a,b,u,d,depth+1),(a,b,c,u,depth+1)])
        else:
            x=Q(1,3)-u*h
            y=h*(Q(1,3)-3*u/2)
            top=Q(2*trig(y)[1]-trig(x)[0]-trig(2*x)[0],2*S)
            top+=Q(22,21)*(b-a)+42*(d-c)
            need(top<Q(-1,100),"uniform negative band")
            uppers.append(top)
    need(not pending and uppers,"incomplete subdivision")
    for x,y in ((Q(15,32),Q(1,2)),(Q(15,16),0),(Q(7,8),0),(Q(3,4),0)):
        need(100*(2*trig(y)[0]-trig(x)[1]-trig(2*x)[1])>18*S,"prefix margin")
    return len(uppers),max(uppers)


def margins():
    """Check the rational constants in the phase and prefix estimates."""
    a, b = Q(3141,1000), Q(22,7)
    need(a*S < P and P+1 < b*S, "pi for rational margins")
    l, h = Q(1732,1000), Q(17321,10000)
    need(l*l < 3 < h*h, "analytic margin")
    need(12*Q(283,100) < 51 and Q(283,100)**2>8, "analytic margin")

    # Phase estimate for the first negative component.
    u=Q(143,35)
    angle=u**3/(810*(1-u*u/36))
    need(angle < Q(15701,100000)<a/20, "analytic margin")
    lo=(2*a/3-h)*2/(3*b)
    hi=(4*b/3-l)/(9*a)
    need(Q(76,1000)<lo<hi<Q(88,1000), "analytic margin")

    # Attachment in the failure bands, using the extremes of the initial cell.
    aa0, aa1=Q(19,3)+Q(147,2**19),Q(19,3)+Q(148,2**19)
    bb0, bb1=16+Q(32,2**19),16+Q(33,2**19)
    hh0,hh1=3*bb0+Q(9,2)*aa0,3*bb1+Q(9,2)*aa1
    need(Q(6333,1000)<aa0<aa1<Q(6335,1000) and 16<bb0<bb1<Q(16001,1000), "analytic margin")
    need(Q(765,10)<hh0<hh1<Q(7651,100), "analytic margin")
    m0=-2*b*bb1-3*b*aa1/2+l*hh0
    m1=4*a*bb0-3*b*aa1-h*hh1
    need(m0>2 and m1>8, "analytic margin")
    e=Q(1,2**18)
    lam=77*e
    need(hh1/(1-3*aa1*e)<77 and 2*lam<Q(1,1000), "analytic margin")
    need(2*b*(Q(3,2)+lam)*aa1<60 and 60+77*h/4<96, "analytic margin")
    need(2*a*(1-(2*b*bb1/256)**2/6)>6, "analytic margin")


    def s_lower(x):
        return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(6))


    for r,t in [(7,Q(70,100)),(6,Q(999,1000))]:
        x,y=2*a*bb0/2**r,2*b*bb1/2**r
        need(s_lower(x)-(y-x)>t>Q(60,2**r)+h*lam, "analytic margin")
    need((3*b*Q(148,2**19)+2*b*Q(33,2**19))/4+2*lam<Q(2,1000), "analytic margin")
    need(2**9*Q(148,2**19)<Q(1,4) and 2**9*Q(33,2**19)<Q(1,2), "analytic margin")
    need((Q(89,20)-Q(7,4))/(3*Q(7,4))==Q(18,35), "analytic margin")
    z=4*b
    err=e*((z*bb1)**2/2+5*(z*aa1)**2/4+3*77*z*aa1+3*h*77*aa1)
    need(err < Q(1,4), "analytic margin")

    # Two rounds of localization in the success bands.
    delta=Q(89,20)/2**16
    need(2+b<6 and 2+2*b<12, "analytic margin")


    def radius(U,V):
        return z*U+(z*V)**2/2+5*(z*U)**2/4+3*z*U


    rough=radius(2,Q(10,3)+2*delta)
    fine=radius(Q(1,10),Q(1,3))
    need(rough<2000 and fine<18, "analytic margin")
    need(h-2*a/3+2000*delta<0, "analytic margin")
    need(b*(Q(4,3)-Q(9,10))-l+2000*delta<0, "analytic margin")
    need(h-a*(Q(2,3)-Q(3,2)*Q(76,1000))+18*delta<0, "analytic margin")
    need(b*(Q(4,3)-9*Q(88,1000))-l+18*delta<0, "analytic margin")
    need(delta*(2+2*b*Q(89,20)*Q(88,1000))<Q(1,100), "analytic margin")


def retained():
    wave=[trig(Q(i,D)) for i in range(D)]
    masks=[]
    for i in range(D):
        upper=max(wave[i][1],wave[(i+1)%D][1])
        upper+=max(wave[k%D][1] for k in range(2*i,2*i+3))
        masks.append(upper)
    cells=set()
    for j in range(D):
        vertical=2*min(wave[j][0],wave[(j+1)%D][0])
        for i,horizontal in enumerate(masks):
            v=vertical-horizontal
            if 1000*v>2*S:
                cells.add((i,j))
            else:
                # The width of each sine enclosure is 104 units.
                need(1000*(v+416)<2*S,"unresolved cell")
    return cells


def flood(adj):
    reached={START}
    layer={START}
    while layer:
        layer={w for v in layer for w in adj[v]}-reached
        reached.update(layer)
    return reached


def graph():
    cells=retained()
    need(START in cells,"initial vertex")
    digest=sha256()
    for i,j in sorted(cells):
        digest.update((i*D+j).to_bytes(3,"big"))
    # Build the graph by enumerating the four possible predecessors of each target.
    parents={v:[] for v in cells}
    children={v:[] for v in cells}
    for v in cells:
        x,y=v
        for a in (x//2,x//2+D//2):
            for b in (y//2,y//2+D//2):
                u=(a,b)
                if u in cells:
                    children[u].append(v)
                    parents[v].append(u)
    comp=flood(parents)&flood(children)
    neighbours={u:[v for v in children[u] if v in comp] for u in comp}
    vec={u:int(u==START) for u in comp}
    counts={}
    for n in range(1,801):
        vec={u:sum(vec[v] for v in row) for u,row in neighbours.items()}
        if n in (16,32,64,128,256,512,800):
            counts[str(n)]=str(vec[START])
    need(vec[START]>2**920,"dimension threshold")
    return {"side":D,"start":list(START),"margin":"1/1000","retained":len(cells),
            "cells_sha256":digest.hexdigest(),"component":len(comp),
            "edges":sum(len(row) for row in neighbours.values()),"returns":counts}


def unique(pairs):
    out={}
    for key,val in pairs:
        need(key not in out,"duplicate field")
        out[key]=val
    return out


def parse(raw):
    need(0<len(raw)<=20000,"certificate size")
    doc=json.loads(raw.decode("ascii"),object_pairs_hook=unique)
    need(isinstance(doc,dict) and
         set(doc)=={"format","root_scale","left_numerators","subdivision","walks"}
         and doc["format"]=="tent-v1","certificate fields")
    return doc


def compare(record,actual):
    # Comparing JSON strings also distinguishes integer values from floats and booleans.
    need(json.dumps(record,sort_keys=True)==json.dumps(actual,sort_keys=True),"walk counts")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",nargs="?",type=Path,default=CERT)
    a=p.parse_args()
    raw=a.certificate.read_bytes()
    doc=parse(raw)
    margins()
    lo,hi=roots(doc)
    terms,upper=band(doc["subdivision"])
    actual=graph()
    compare(doc["walks"],actual)
    print("Gap ratio strictly between",lo,"and",hi)
    print("Success band",terms,"boxes, upper bound",upper)
    print("Cells",actual["retained"],"component",actual["component"],"edges",actual["edges"])
    print("800-step returns",actual["returns"]["800"])
    print("Count exceeds 2^920. Verified",sha256(raw).hexdigest())


if __name__=="__main__":
    main()
