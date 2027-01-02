"""Rebuild the v0.15.0 source, declaration and statement ledgers. Python 3.11+."""
from pathlib import Path
from collections import Counter
import json, re, subprocess
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'research-audit'
BASE='6c433043aa4189730e6dbe8ab882ff23a36442a9'
TYPE=dict(thm='定理',lem='引理',cor='推论',prop='命题',rem='注',exmp='例')
K='|'.join(TYPE)
ENV=re.compile(r'\\begin\{('+K+r')\}(.*?)\\end\{\1\}',re.S)
EVENT=re.compile(r'\\appendix\b|\\section\{|\\begin\{(?:'+K+r')\}')
TOPIC=dict(arcs='移动圆弧与有限轨道',bessel='Riccati 方程与 Bessel 零点',cylinders='圆柱图罗马支配',
 directions='约数和与不规则取样',ellipses='椭圆周长关系',exponents='稀疏分母与指定指数',
 flint='Flint–Hills 值的独立性',liouvillian='指数代数、反演、零点与插值',palindromes='回文级数与数字耦合',
 projections='数字测度与投影',quadratic='移动二次靶',radial='Lambert 级数与逃逸集',
 sector='三相位极值',seven='七个周长与模导数',tents='三角权与符号检验')
TEST=dict(directions=['ratio','signs'],ellipses=['ellipses','ellipse_calculators'])
REVIEW={'liouvillian':'independence',**dict.fromkeys(['bessel','palindromes','ellipses','seven','cylinders'],'special')}

def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT).decode('utf8')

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
    grades=read('assessments.json') if (OUT/'assessments.json').exists() else {}
    topics={}
    inventory=[]
    pages=['# 原稿逐项清单','', '编号固定绑定 [v0.15.0](../README.md)。每行链接到原文，连同该节定义、前提及引用公式阅读。JSON 另存双语原句、英文规格化文本、引用边、证明位置、来源提交及审查字段。','',
           '证明定位只抓紧随或有标题回指的证明。分节证明及正文推导须查全文。E 表示单项证据仍不足。例、注及未编号线索另计。原稿分组只供定位。L0–L4 采用本次口径。','']
    for src,vs in sorted(versions.items()):
        topic=src.split('/')[1]
        s=vs[-1][1]
        name=group(s,re.search(r'\\def\\PaperName\{',s).end()-1)[0]
        bib=src.replace('article.inc','references.bib')
        tests=['verification/test_'+x+'.py' for x in TEST.get(topic,[topic]) if 'verification/test_'+x+'.py' in files]
        topics[topic]=dict(subject=TOPIC[topic],title=select(name),title_zh=select(name,True),
            first_path_commit=vs[0][0],release=release_of(vs[0][0]),sources=[src,bib],
            bibliography=re.findall(r'^@\w+\{([^,]+),',git('show',BASE+':'+bib),re.M),
            tests=tests,coverage='FORMALIZATION.md',review='referee-reports/'+REVIEW.get(topic,'analysis')+'.md')
        pages.extend(['## '+TOPIC[topic]+' · '+topic,'',select(name,True),'',
                      '|编号及原文|类型|主题或节名|证明定位|原创性 / 发表|','|---|---|---|---|---|'])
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
                heading=select(group(s,e.end()-1)[0],True)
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
            header=oid.get('subject',heading)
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
            proof_lines=[[line(s,p.start()),line(s,p.end())] for p in selected]
            evidence=m[0]+' '.join(p[0] for p in selected)
            a=grades.get(aid,{})
            normalized=' '.join(re.sub(r'\\label\{[^}]*\}','',select(m[2])).split())
            row=dict(id=aid,topic=topic,kind=kind,number=num,subject=header,source=src,lines=[start,end],label=label,
                     first_exact_commit=h,first_path_commit=vs[0][0],first_release_containing_text=release_of(h),
                     original=m[0],normalized_en_tex=normalized,section=heading,section_start=context,
                     definitions_and_references={k:index.get(k) for k in refs(evidence)},theorem_dependencies=a.get('depends',[]),
                     prior_keys=citations(evidence),prior_search=topics[topic]['review'],edition_groups=groups,
                     section_inputs=sorted({oldgroups[k]['input'] for k in groups}),assumptions=a.get('assumptions','See statement, standing hypotheses and referenced definitions'),
                     proof_locations=proof_lines,proof_status='linked written proof' if proof_lines else 'in context or deferred, check text',
                     verification_scripts=tests,computations='topic checks only' if tests else 'no dedicated unit suite mapped',
                     formal_signatures_to_compare=sorted({t for k in groups for t in oldgroups[k]['lean']}),
                     lean=a.get('lean','unmatched, see FORMALIZATION.md'),originality=a.get('originality','E'),
                     publication_grade=a.get('value','E'),reason=a.get('reason','需逐项核对，专题意见不可自动移用于本条。'),
                     destination=a.get('paper'),reviewed=bool(a))
            inventory.append(row)
            pages.append(f"|[{aid}](../{src}#L{start}-L{end})|{TYPE[kind]}|"+header.replace('|','&#124;')+
                         '|'+(', '.join(str(t[0]) for t in proof_lines) or '随文核')+f"|{row['originality']} / {row['publication_grade']}|")
        pages.append('')
    assert set(topics)==set(TOPIC) and len({r['id'] for r in inventory})==len(inventory)
    assert not set(grades)-{r['id'] for r in inventory}
    stats=dict(Counter(r['kind'] for r in inventory))
    stats['total']=len(inventory)
    stats['assessed']=sum(r['reviewed'] for r in inventory)
    pages[2:2]=[' · '.join(f'{TYPE[t]} {stats[t]}' for t in TYPE)+f"。共 {len(inventory)} 项，含 {stats['assessed']} 条有单项判词的记录。按排版环境统计，不直接用于计算原创贡献数。",'']
    dump('INVENTORY.json',dict(base=BASE,summary=stats,topics=topics,entries=inventory))
    (OUT/'INVENTORY.md').write_text('\n'.join(pages).rstrip()+'\n',encoding='utf8',newline='\n')
    print(stats,len(files),len(declarations))
if __name__=='__main__':
    run()
