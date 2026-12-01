"""Diagnostic replay of the JSON examples printed in witness-format.tex.

The universal induction arguments remain in the article; finite replay alone
does not establish witness validity. No general witness validator is claimed.
"""
import hashlib, json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
def f(name, *args): return (name, tuple(args))
def s(t): return f('s',t)
ZERO=f('0'); ONE=f('1'); H=f('h')
def numeral(n):
    t=ZERO
    for _ in range(n): t=s(t)
    return t

def parse(text):
    tokens=re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[(),]',text)
    it=iter(tokens);tok=next(it,None)
    def term():
        nonlocal tok
        name=tok;assert name not in (None,'(',')',',')
        tok=next(it,None);args=[]
        if tok=='(':
            tok=next(it,None);args.append(term())
            while tok==',':tok=next(it,None);args.append(term())
            assert tok==')';tok=next(it,None)
        return f(name,*args)
    out=term();assert tok is None;return out

def position(text):return () if text=='root' else tuple(map(int,text.split('.')))
def at(t,p):
    for i in p:t=t[1][i-1]
    return t
def replace(t,p,u):
    if not p:return u
    args=list(t[1]);args[p[0]-1]=replace(args[p[0]-1],p[1:],u)
    return f(t[0],*args)
def action(text):
    r,p=text[1:-1].split(',');return r,position(p)

def context_rule(t,r):
    if r=='r2':assert t==H;return ZERO
    if r=='r3':assert t==H;return ONE
    assert r=='r1' and t[0]=='f' and len(t[1])==3
    a,b,x=t[1];assert a==s(ZERO) and b==s(ONE)
    return f('g',f('f',x,x,x))

def block(t,strings,prefix,rule):
    for text in strings:
        r,p=action(text);p=prefix+p
        t=replace(t,p,rule(at(t,p),r))
    return t

def recurrent_rule(t,r):
    assert t[0]=='f' and len(t[1])==2
    x,y=t[1]
    for _ in range(3):assert y[0]=='s' and len(y[1])==1;y=y[1][0]
    if r=='r1':return f('f',s(s(x)),s(y))
    assert r=='r2' and y==ZERO
    for _ in range(7):x=s(x)
    return f('f',ZERO,x)

def main():
    source=(HERE/'witness-format.tex').read_text()
    objects=[json.loads(t) for t in re.findall(r'\\begin\{verbatim\}\s*(\{.*?\})\s*\\end\{verbatim\}',source,re.S)]
    assert len(objects)==3
    exported=json.loads((HERE/'evidence/nti-ex7_4.json').read_text())
    assert objects[2] == exported
    fixtures = HERE.parent/'nonterm-witness/examples'
    for obj, name in zip(objects[:2], ['loop-trs.ari','recpair.ari']):
        assert obj['input_sha256'] == hashlib.sha256((fixtures/name).read_bytes()).hexdigest()
    for w in objects:
        assert type(w['format_version']) is int and w['format_version']==1
        assert set(w)=={'format_version','input_sha256','rewriting_strategy','start','stem','loop','loop_prefix'}
        assert w['rewriting_strategy']=='no_strategy'
        assert w['loop'] and all(w['loop'])
    w=objects[0];t=parse(w['start']);start=t;q=position(w['loop_prefix']);assert q==(1,) and not w['stem']
    expected=t
    for k in range(12):
        t=block(t,w['loop'][0],q*k,context_rule);expected=f('g',expected);assert t==expected
    failed=False
    try:
        t=block(start,w['loop'][0],(),context_rule)
        block(t,w['loop'][0],(),context_rule)
    except (AssertionError,IndexError):failed=True
    assert failed # A permitted count need not be a feasible one.
    # Read the actual replacement loop printed in the article, not a proxy example.
    variants=re.findall(r'\\begin\{verbatim\}\s*"loop":\s*(.*?)\s*\\end\{verbatim\}',source,re.S)
    assert len(variants)==1
    any_witness={**objects[0], 'loop':json.loads(variants[0])}
    sys.path.insert(0,str(HERE.parent/'TRS_Standard/tools'))
    from nonterm_witness import ari, passes, parse as parse_input_term
    signature, rules = ari(fixtures/'loop-trs.ari')
    choices=[(1,)*k+p for k in range(12) for p in [(1,1),(2,1),()]]
    endpoints=list(passes(any_witness,rules,signature,[(1,)]*12,choices=choices))
    expected=parse_input_term(any_witness['start'],signature)
    for k,(endpoint,total) in enumerate(endpoints):
        expected=('f','g',(expected,))
        assert endpoint==expected and total==3*(k+1)
    # At phase 1, this choice is outside the accumulated prefix (1,).
    bad_choices=choices.copy();bad_choices[3]=(2,1)
    try:
        list(passes(any_witness,rules,signature,[(1,)]*12,choices=bad_choices))
    except ValueError as error:
        assert 'outside the current prefixed subterm' in str(error)
    else:
        raise AssertionError('An any choice outside the accumulated prefix was accepted')
    w=objects[1];assert position(w['loop_prefix'])==()
    t=block(parse(w['start']),w['stem'],(),recurrent_rule)
    steps=len(w['stem'])
    for k in range(12):
        assert t==f('f',numeral(4*k+2),numeral(3))
        t=block(t,w['loop'][0],(),recurrent_rule);steps+=1
        for _ in range(2*k+3):t=block(t,w['loop'][1],(),recurrent_rule);steps+=1
        assert t==f('f',numeral(4*k+6),numeral(3))
    out=dict(scope='Finite diagnostic replay, not a proof or a general witness validator',
        tex_sha256=hashlib.sha256((HERE/'witness-format.tex').read_bytes()).hexdigest(),
        printed_json_examples=3,context_passes=12,context_steps=36,
        invalid_second_repetition_in_same_pass_rejected=True,
        any_position_passes=len(endpoints),any_position_steps=endpoints[-1][1],
        any_outside_prefix_rejected=True,recurrent_passes=12,recurrent_steps_including_stem=steps,
        all_checks_passed=True,universal_justification='Inductions on g^k(t) and u_k in the article')
    (HERE/'evidence/witness-format-checks.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
