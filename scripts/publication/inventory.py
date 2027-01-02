"""Rebuild the v0.15.0 source, declaration and statement ledgers. Python 3.11+."""
from pathlib import Path
from collections import Counter
import json, re, subprocess
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'research-audit'
BASE='6c433043aa4189730e6dbe8ab882ff23a36442a9'
TYPE=dict(thm='theorems',lem='lemmas',cor='corollaries',prop='propositions',rem='remarks',exmp='examples')
K='|'.join(TYPE)
ENV=re.compile(r'\\begin\{('+K+r')\}(.*?)\\end\{\1\}',re.S)
EVENT=re.compile(r'\\appendix\b|\\section\{|\\begin\{(?:'+K+r')\}')
TOPIC='arcs bessel cylinders directions ellipses exponents flint liouvillian palindromes projections quadratic radial sector seven tents'.split()
TEST=dict(directions=['ratio','signs'],ellipses=['ellipses','ellipse_calculators'])
REVIEW={'liouvillian':'independence',**dict.fromkeys(['bessel','palindromes','ellipses','seven','cylinders'],'special')}

def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT).decode('utf8')

# Manually located in the fixed edition. A span can include surrounding arguments.
SECTIONS={
    'arcs-1.2':[[231,271],[272,325]],'arcs-8.1':[[371,377]],
    'bessel-1.1':[[575,576]],'bessel-7.1':[[504,576]],'bessel-8.1':[[588,609]],
    'directions-1.4':[[115,116]],'exponents-1.1':[[91,302],[303,313]],
    'liouvillian-19.1':[[2540,2590]],'liouvillian-19.2':[[2526,2535],[2592,2595]],
    'liouvillian-21.1':[[2916,2982]],'liouvillian-23.1':[[3254,3392]],
    'liouvillian-31.1':[[5067,5108]],'liouvillian-32.1':[[5261,5335]],
    'liouvillian-33.3':[[5485,5528]],'liouvillian-34.1':[[5616,6154]],
    'liouvillian-41.1':[[6940,6973]],'projections-1.2':[[275,322],[323,382]],
    'radial-1.1':[[275,336],[687,689]],'radial-1.3':[[338,476],[477,764]]
}

def dump(name,data):
    (OUT/name).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')

def read(name):
    return json.loads((OUT/name).read_text(encoding='utf8'))

def group(s,i):
    assert s[i]=='{',s[i:i+40]
    n,j=1,i+1
    while n:
        if s[j]=='\\':
            j+=2
            continue
        n+=(s[j]=='{')-(s[j]=='}')
        j+=1
    return s[i+1:j-1],j

def select(s,zh=False):
    s=re.sub(r'(?<!\\)%[^\n]*\n','',s)
    chunks=[]
    while (m:=re.search(r'\\Bi\s*(?=\{)',s)):
        chunks.append(s[:m.start()])
        a,i=group(s,m.end())
        b,j=group(s,re.search(r'\S',s[i:]).start()+i)
        chunks.append(select(b if zh else a,zh))
        s=s[j:]
    return ''.join(chunks)+s

def line(s,i):
    return 1+s.count('\n',0,i)

def refs(s):
    return sorted(set(re.findall(r'\\(?:eq|auto)?ref\{([^}]+)\}',s)))

def citations(s):
    return sorted({k.strip() for keys in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',s)
                   for k in keys.split(',')})

def run():
    releases=read('releases.json')
    history=[]
    versions={}
    for row in git('log','--reverse','--pretty=format:%H%x09%aI%x09%cI%x09%s',BASE).splitlines():
        h,a,c,subject=row.split('\t',3)
        paths=git('diff-tree','--root','--no-commit-id','--name-only','-r',h).splitlines()
        history.append(dict(commit=h,author_date=a,committer_date=c,subject=subject,paths=paths))
        for p in paths:
            if p.endswith('/article.inc'):
                versions.setdefault(p,[]).append((h,git('show',h+':'+p)))
    order=[x['commit'] for x in history]
    def release_of(h):
        return min((r for r in releases if order.index(r['commit'])>=order.index(h)),key=lambda r:r['published_at'])['tag']
    import io,zipfile
    snapshot=zipfile.ZipFile(io.BytesIO(subprocess.check_output(['git','archive','--format=zip',BASE],cwd=ROOT)))
    files={}
    declarations=[]
    scripts={}
    for record in git('ls-tree','-r',BASE).splitlines():
        obj,p=record.split('\t')
        initial=next(x['commit'] for x in history if p in x['paths'])
        files[p]=dict(blob=obj.split()[-1],first_path_commit=initial)
        if p.startswith('lean/ExactResults/') and p.endswith('.lean'):
            text=snapshot.read(p).decode('utf8')
            for m in re.finditer(r'^(theorem|lemma|instance) ([^\s:]+)',text,re.M):
                end=text.find(':=',m.end())
                declarations.append(dict(id='ExactResults.'+Path(p).stem+'.'+m[2],source=p,
                    line=line(text,m.start()),kind=m[1],signature_excerpt=text[m.start():end].strip(),
                    first_module_commit=initial))
        elif p.endswith('.py'):
            scripts[p]=dict(first_commit=initial,tests=re.findall(r'^\s*def (test_\w+)\(',git('show',BASE+':'+p),re.M))
    assert len({x['id'] for x in declarations})==len(declarations)==2146
    dump('sources.json',dict(history=history,files=files,scripts=scripts))
    dump('lean.json',declarations)
    old=read('../docs/liouvillian/RESULTS.json')
    oldentries={e['number']:e for e in old['entries']}
    oldgroups={g['id']:g for g in old['groups']}
    topics={}
    inventory=[]
    pages=['# Index of the released preprints','',
           'See the [audit notes](BASELINE.md) for the counting convention. The [JSON index](INVENTORY.json) includes English statements, context, proof locations and the earliest commit with the exact source wording. Nineteen references point to sections, specializations or in-text arguments. These locations identify where to look and do not certify the reasoning. Read each statement with the definitions and assumptions in its section.','']
    for src,vs in sorted(versions.items()):
        topic=src.split('/')[1]
        s=vs[-1][1]
        name=group(s,re.search(r'\\def\\PaperName\{',s).end()-1)[0]
        bib=src.replace('article.inc','references.bib')
        tests=['verification/test_'+x+'.py' for x in TEST.get(topic,[topic]) if 'verification/test_'+x+'.py' in files]
        topics[topic]=dict(title=select(name),
            first_path_commit=vs[0][0],release=release_of(vs[0][0]),sources=[src,bib],
            bibliography=re.findall(r'^@\w+\{([^,]+),',git('show',BASE+':'+bib),re.M),
            tests=tests,coverage='FORMALIZATION.md')
        pages.extend(['## '+select(name),'','|Original text|Type|Section|Proof lines|','|---|---|---|---|'])
        index={m[1]:line(s,m.start()) for m in re.finditer(r'\\label\{([^}]+)\}',s)}
        proofs=list(re.finditer(r'\\begin\{prf\}(.*?)\\end\{prf\}',s,re.S))
        sec=n=0
        appendix=False
        matches={m.start():m for m in ENV.finditer(s)}
        for e in EVENT.finditer(s):
            if e[0]==r'\appendix':
                appendix=True
                sec=0
                continue
            if e[0].startswith(r'\section'):
                sec+=1
                n=0
                heading=select(group(s,e.end()-1)[0])
                context=line(s,e.start())
                continue
            n+=1
            m=matches[e.start()]
            num=(chr(64+sec) if appendix else str(sec))+'.'+str(n)
            kind=m[1]
            label=re.search(r'\\label\{([^}]+)\}',m[2][:200])
            label=label[1] if label and not label[1].startswith('eq:') else None
            aid=topic+'-'+num
            start,end=line(s,m.start()),line(s,m.end())
            oid=oldentries[num] if topic=='liouvillian' else {}
            if oid:
                assert oid['kind']==kind and oid['lines']==[start,end], (num,oid,start,end)
                label=oid['label']
            header=heading
            groups=oid.get('groups',[])
            selected=[]
            for pf in proofs:
                if pf.start()<m.end():
                    continue
                near=not s[m.end():pf.start()].strip()
                named=pf[1].startswith('[') and label and label in refs(pf[1].split('\n')[0])
                if near or named:
                    selected.append(pf)
            h=next(h for h,t in vs if m[0] in t)
            proof_lines=[[line(s,p.start()),line(s,p.end())] for p in selected] or SECTIONS.get(aid,[])
            evidence=m[0]+' '.join(p[0] for p in selected)
            normalized=' '.join(re.sub(r'\\label\{[^}]*\}','',select(m[2])).split())
            row=dict(id=aid,topic=topic,kind=kind,number=num,subject=header,source=src,lines=[start,end],label=label,
                     first_exact_commit=h,first_path_commit=vs[0][0],first_release_containing_text=release_of(h),
                     english_tex=select(m[2]),normalized_en_tex=normalized,section=heading,section_start=context,
                     definitions_and_references={k:index.get(k) for k in refs(evidence)},
                     prior_keys=citations(evidence),edition_groups=groups,
                     section_inputs=sorted({oldgroups[k]['input'] for k in groups}),
                     proof_locations=proof_lines,proof_status=('specialization of 19.1' if aid=='liouvillian-19.2' else
                              'section or in-text argument' if aid in SECTIONS else
                              'linked written proof' if proof_lines else 'example or remark'),
                     verification_scripts=tests,computations='topic checks only' if tests else 'no dedicated unit suite mapped',
                     formal_signatures_to_compare=sorted({t for k in groups for t in oldgroups[k]['lean']}),
                     coverage_guide='FORMALIZATION.md')
            inventory.append(row)
            locs=', '.join(str(u)+'-'+str(v) for u,v in proof_lines) or 'see text'
            pages.append(f"|[{aid}](../{src}#L{start}-L{end})|{kind}|"+header.replace('|','&#124;')+'|'+locs+'|')
        pages.append('')
    assert set(topics)==set(TOPIC) and len({r['id'] for r in inventory})==len(inventory)
    stats=dict(Counter(r['kind'] for r in inventory))
    stats['total']=len(inventory)
    pages[2:2]=[', '.join(f'{stats[t]} {TYPE[t]} ({t})' for t in TYPE)+'.','']
    dump('INVENTORY.json',dict(base=BASE,summary=stats,topics=topics,entries=inventory))
    (OUT/'INVENTORY.md').write_text('\n'.join(pages).rstrip()+'\n',encoding='utf8',newline='\n')
    print(stats,len(files),len(declarations))
if __name__=='__main__':
    run()
