"""Replay the division traces from the CPF transcription against original ARI rules."""
import argparse, json, re
from pathlib import Path

def main():
    a=argparse.ArgumentParser();a.add_argument('--project',type=Path,default=Path(__file__).resolve().parent.parent/'TRS_Standard')
    root=a.parse_args().project
    here=Path(__file__).resolve().parent
    src=(root/'TPDP-TRS_Standard/AProVE_06/div_notTermin.ari').read_text()
    tokens=iter(re.findall(r'\|[^|]*\||[()]|[^\s()]+',re.sub(r';[^\n]*','',src)))
    def read(t):
        if t!='(':return t.strip('|')
        out=[]
        for t in tokens:
            if t==')':return out
            out.append(read(t))
        raise ValueError('Unclosed expression')
    forms=[read(t) for t in tokens]
    sig={f[1]:int(f[2]) for f in forms if f[0]=='fun'}
    def term(t):
        if isinstance(t,list):return ('f',t[0],tuple(term(x) for x in t[1:]))
        return ('f',t,()) if t in sig else ('v',t)
    rules=[(term(f[1]),term(f[2])) for f in forms if f[0]=='rule']
    def match(p,t,m):
        if p[0]=='v':
            if p[1] in m:assert m[p[1]]==t
            else:m[p[1]]=t
        else:
            assert p[:2]==t[:2] and len(p[2])==len(t[2])
            for x,y in zip(p[2],t[2]):match(x,y,m)
    def subst(t,m):return m[t[1]] if t[0]=='v' else ('f',t[1],tuple(subst(x,m) for x in t[2]))
    def step(t,n,pos):
        if not pos:
            m={};l,r=rules[n-1];match(l,t,m);return subst(r,m)
        i=pos[0]-1;args=list(t[2]);args[i]=step(args[i],n,pos[1:]);return ('f',t[1],tuple(args))
    def run(t,seq):
        for n,p in seq:t=step(t,n,p)
        return t
    def f(n,*args):return ('f',n,args)
    zero=f('0');one=f('s',zero);two=f('s',one)
    K=f('div',f('plus',one,one),two);T=f('div',zero,K)
    transcription=root/'results/AProVE_06/div_notTermin/div_notTermin-certificate.tex'
    latex=transcription.read_text();table=latex.split('Step&Rule&Position&Rule&Position')[1].split('\\end{longtable}')[0]
    p1=[];p0=[]
    def pos(s):return () if s in ('\\epsilon','\\varepsilon') else tuple(map(int,s.split('.')))
    for line in table.splitlines():
        if not re.match(r'^\s*\d+\s*&',line):continue
        cells=[cell.strip() for cell in line.split('&')];p1.append((int(cells[1]),pos(cells[2].strip('$'))))
        if cells[3] not in ('', '--'):p0.append((int(cells[3]),pos(cells[4].split('$')[1])))
    assert len(p1)==26 and run(K,p1)==one
    assert len(p0)==18 and run(K,p0)==zero
    def lift(seq,p):return [(n,p+q) for n,q in seq]
    loop=[(13,())]+lift(p1,(1,1))+[(5,(1,)),(1,(1,)),(15,())]+lift(p0,(1,2))+[(1,(1,)),(17,())]+lift(p0,(1,1,2))+[(6,(1,1))]
    assert len(loop)==69 and run(T,loop)==f('s',T)
    result=dict(scope='Independent replay of the helper table in results/AProVE_06/div_notTermin/div_notTermin-certificate.tex against original ARI rules',helper_lengths=[len(p1),len(p0)],loop_length=len(loop),conclusion='T ->^69 s(T)',all_checks_passed=True)
    (here/'evidence/example-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)

if __name__=='__main__':main()
