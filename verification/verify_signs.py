"""Independent integer verification for the five dyadic sign windows."""
import argparse
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path

SCALE = 14680064
N = 1278
ORDER = [(3, 6), (3, 15), (3, 30), (3, 75), (4, 42)]


def check(test, message):
    if not test:
        raise ValueError(message)


def base():
    """Solve the monotone quadratic inequality by bisection."""
    q = 2**1279-1
    lo, hi = 0, q
    while hi-lo > 1:
        p = (lo+hi)//2
        if p*(p+q) < q*q:
            lo = p
        else:
            hi = p
    check(lo*(lo+q) < q*q < hi*(hi+q) and gcd(q, lo) == 1, "root")
    return lo, q


def folds(k, sums, end, left, right):
    """Use the positive-digit folding rule, including a trailing one."""
    word = [0, 2**k[0]-1, 1]
    for j in range(1, len(k)):
        t = 2**(k[j]-2*k[j-1])
        tail = word[-1:0:-1]
        if tail[0] == 1:
            word.extend([t-1, 1+tail[1], *tail[2:]])
        else:
            word.extend([t-1, 1, tail[0]-1, *tail[1:]])
    check(len(word) % 2 == 1 and min(word[1:]) > 0, "fold parity")
    values, distances = [], []
    for j in range(len(word)):
        a, b = 1, 0
        for d in reversed(word[:j+1]):
            a, b = d*a+b, a
        values.append((a, b))
        v = 1280*((a << end)-sums[-1]*b)
        gap = max(left*b-v, v-right*b)
        check(gap > 0, "fold cut")
        distances.append(1000*gap//(1792*b))
    check((a << end) == b*sums[-1], "fold value")
    for u in sums:
        check(any((a << end) == b*u for a, b in values[::2]), "missing partial sum")
    return values, min(distances)


def inputs(m, u):
    p, q = base()
    end = u*N
    k = [m*N]
    while True:
        j = len(k)
        t = 2*k[-1]+k[0]+35*j
        if t >= end:
            break
        k.append(t)
    check(35**2 <= N < 36**2 and m*(2**j-1) < u < m*(2**(j+1)-1),
          "level count")
    check(end % 2 == 0 and end-k[-1] > 40, "last level")
    residue = 5*pow(2, end-k[-1], 7) % 7
    left, right = 2023-256*residue, 2030-256*residue
    check(448 < left < right < 1344, "phase offsets")
    sums = [sum(2**(end-d) for d in k[:i]) for i in range(j+1)]
    folded, clearance = folds(k, sums, end, left, right)
    den = (1792*q) << end
    points = [((1792*p) << end)+1280*q*x for x in sums]
    lo, hi = points[-1]+left*q, points[-1]+right*q
    check(0 < lo < hi < den and (hi-lo) << (end+8) == den, "endpoints")
    anchors = {}
    for i, t in enumerate(k):
        c = points[i]
        g = gcd(c, den)
        check(not anchors or den//g > max(anchors), "anchor order")
        anchors[den//g] = c//g
        check((7*(lo-c) << t) >= 5*den and (4*(hi-c) << t) <= 3*den,
              "anchor offset")
        stop = end-14 if i+1 == len(k) else k[i+1]-15
        check((hi-points[i+1]) << (stop+14) <= den, "drift")
    check(len(anchors) == len(k), "anchor collision")
    return k, end, left, right, (lo, hi, den), anchors, folded, clearance


def scan(endpoints, anchors, k, folded):
    """Synchronize the two endpoint Euclidean algorithms."""
    lo, hi, den = endpoints
    a, b, c, d = lo, den, hi, den
    root, modulus = base()
    x, y, h, v = 0, 1, 1, 0
    count, early = 0, 0
    digest = hashlib.sha256()
    low, high, bits, positions, big = [], [], [], [], []
    extra = [0]*len(k)
    while True:
        check(b != 0 and d != 0, "endpoint terminates")
        t, r = divmod(a, b)
        z, w = divmod(c, d)
        if t != z:
            check(r*w > 0, "boundary at first divergence")
            break
        digest.update(("%x\n" % t).encode("ascii"))
        if count:
            check(t > 0, "nonpositive digit")
            upper = (t+2)*(1+isqrt(t+2))
            if v in anchors:
                check(h == anchors[v] and v == sorted(anchors)[len(low)],
                      "wrong anchor")
                lower = t*isqrt(t)
                check(1000000*lower**2 >= 998001*t**3, "weak anchor weight")
                low.append(lower)
                high.append(upper)
                bits.append(((t**3).bit_length()+1)//2)
                positions.append(count-1)
            else:
                i = sum(2*(v.bit_length()-1) >= j for j in k)-1
                if i < 0:
                    early += upper
                else:
                    extra[i] += upper
                if t.bit_length() > 100:
                    num = 7*(h*modulus-root*v)
                    divisor = 5*modulus*v
                    indices = [j for j, (f, g) in enumerate(folded)
                               if f*divisor == num*g]
                    check(v % modulus == 0 and len(indices) == 1, "large digit")
                    big.append([count-1, v.bit_length(), t.bit_length(), indices[0]])
        count += 1
        x, y, h, v = h, v, x+t*h, y+t*v
        a, b, c, d = b, r, d, w
    check(abs(x*v-y*h) == 1 and len(low) == len(k), "prefix")
    trace = {"prefix_length": count, "cutoff_bits": v.bit_length(),
             "digits_sha256": digest.hexdigest(), "anchor_indices": positions,
             "anchor_lower_bits": bits, "large": big}
    return trace, v, low, high, early, extra


def certify_levels(k, end, cutoff, low, high, early, extra):
    check(cutoff**2 > 2**k[0], "early tail")
    c200 = 22200 + 19*(51*k[0]+24+early)
    h = 0
    while (379*low[0])**2 > ((5*c200)**2 << (5*h+5)):
        h += 1
    check(14 <= h < k[0], "startup")
    # All costs here are multiplied by 200. Round the tail up.
    tail = 1+(1 << (3*(end//2)))//cutoff**3
    previous = 200*(110+tail) + 19*(51*end+24+early)
    for i, bound in enumerate(low):
        check(1000*extra[i] <= bound, "other terms in the group")
        check((previous << 46) < 200*bound, "previous terms too large")
        if i+1 < len(low):
            previous += 19*(high[i]+extra[i])
    check(50*(previous+19*extra[-1]) < low[-1], "last group error")
    return k[0]-h


def interval_sign(x, y):
    """Endpoints in turns multiplied by SCALE. Reject a closed cell boundary."""
    cell, rem = divmod(x-3*SCALE//8, SCALE//2)
    gap = min(rem, SCALE//2-rem-(y-x))
    check(gap > 0 and y > x, "phase boundary")
    return int(cell % 2 == 0), gap


def suffix(end, level, left, right):
    bits, gaps = [], []
    for e in range(13, -1, -1):
        step = end-e-level
        check(5*(1 << step) > 7*(1 << 20), "phase too early")
        u = 256*(5*pow(2, step, 7) % 7) << e
        x, y = (u+left) << (13-e), (u+right) << (13-e)
        bit, gap = interval_sign(x, y)
        gaps.append(gap)
        bits.append(str(bit))
        a, b, c, d = 4*gap, SCALE, 1, 2000
        if not e:
            check(not bit and 256*(x % SCALE) == 33*SCALE and
                  128*(y % SCALE) == 17*SCALE, "final half-turn")
            a, b, c, d = 499, 500, 11, 200
        # ((a/b-2^-20)/18-1/10000)*999/1000 > c/d.
        numerator, denominator = (a << 20)-b, (18*b) << 20
        check((10000*numerator-denominator)*999*d > c*1000*10000*denominator,
              "suffix amplitude")
    return "".join(bits), gaps


def reconstruct():
    windows = []
    for m, u in ORDER:
        k, end, left, right, coords, anchors, turns, clearance = inputs(m, u)
        trace, last, low, high, early, extra = scan(coords, anchors, k, turns)
        start = certify_levels(k, end, last, low, high, early, extra)
        word, gaps = suffix(end, k[-1], left, right)
        trace.update(parameters=[m, u], K=end, levels=k, theta_over_1792=[left, right],
                     fold_length=len(turns), fold_clearance_per_mille=clearance,
                     positive_from=start, last14=word,
                     first_negative=end-13+word.index("0"), phase_gaps=gaps)
        windows.append(trace)
    return dict(format="dyadic-signs-v1", n=N, gap_scale=SCALE, windows=windows)


def parse(raw):
    def reject(_):
        raise ValueError("expected an integer")

    def object_map(pairs):
        obj = dict(pairs)
        check(len(obj) == len(pairs), "duplicate key")
        return obj

    return json.loads(raw.decode("ascii"), object_pairs_hook=object_map,
                      parse_float=reject, parse_constant=reject)


def compare(actual, expected):
    # Encode again so that booleans cannot pass as integers.
    check(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
          "certificate disagrees with independent reconstruction")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("certificate", nargs="?", type=Path,
                     default=(Path(__file__).resolve().parents[1]/"certificates"/"signs.json"))
    source = cli.parse_args().certificate
    observed = parse(source.read_bytes())
    computed = reconstruct()
    compare(observed, computed)
    for row in computed["windows"]:
        print(*row["parameters"], row["prefix_length"], row["positive_from"],
              row["first_negative"], row["last14"])
    print("Verified five closed intervals using integers.")


if __name__ == "__main__":
    main()
