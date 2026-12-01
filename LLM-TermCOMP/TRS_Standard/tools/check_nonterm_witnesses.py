"""Read-only current witness audit. Run from any working directory.

Only registered current artifacts are replayed; historical snapshots/generators
are not current validation. This checks finite replay plus exact family endpoints,
not arbitrary quantified nontermination. Universal arguments are in each audit.
"""
import json,hashlib,copy
from pathlib import Path
import nonterm_witness as V
ROOT=Path(__file__).resolve().parents[1]
P=ROOT/'results/witness-format-v1'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
F=lambda n,*a:('f',n,tuple(a))
def wrap(n,t,k):
    for _ in range(k):t=F(n,t)
    return t

def audit():
    registry=json.loads((P/'current-witness-registry.json').read_text())
    spec=registry['specification']
    # The registry's absolute path is historical provenance, not a runtime input.
    specification=ROOT.parent/'nonterm-witness'/'nonterm-witness.tex'
    if H(specification)!=spec['specification_sha256']:
        raise ValueError('Specification changed: re-review migration before claiming current validity')
    output=[];negative=[]
    for r in registry['originals']:
        bp=ROOT/r['benchmark'];assert H(bp)==r['benchmark_sha256']
        name=bp.stem;d=ROOT/'results'/bp.parent.name/name
        assert H(d/(name+'-certificate.cpf.xml'))==r['certificate_sha256']
        if r['witness_status']!='current-format-validated':
            assert not (d/(name+'-nonterm-witness.json')).exists()
            assert (ROOT/r['legacy_witness']).exists()
            assert r['conflicts'][0]['within_pass_obstruction']
            continue
        p=ROOT/r['witness'];assert H(p)==r['witness_sha256'];w=json.loads(p.read_text())
        sig,rules=V.ari(bp);start=V.parse(w['start'],sig)
        evidence=None;choices=None
        if r.get('position_choices_file'):
            ep=ROOT/r['position_choices_file'];assert H(ep)==r['position_choices_sha256'];evidence=json.loads(ep.read_text());choices=evidence['positions']
            assert evidence['counts']==r['full_pass_counts']
            for source in evidence['sources']:assert H(ROOT/source['path'])==source['sha256']
        freeze=lambda x:tuple(map(freeze,x)) if isinstance(x,list) else x
        for k,(t,steps) in enumerate(V.passes(w,rules,sig,r['full_pass_counts'],choices)):
            if evidence is not None:expected=freeze(evidence['endpoints'][k])
            elif name=='div_notTermin':expected=wrap('s',start,k+1)
            elif name in ('Ex10Functional','OvConsOS_complete_FR'):expected=start
            elif name.startswith('velroyen'):expected=F('while',F('true'),wrap('s',F('0'),6+4*(k+1)))
            elif name in ('emmes-nonloop-ex7_4','emmes-nonloop-ex7_9'):
                xs=F('nil');letter='a' if name.endswith('_4') else 'b'
                for _ in range(k+2):xs=F('cons',F(letter),xs)
                expected=F('f',F('true'),xs)
            else:expected=F('isLNat',F('activate',F('n__natsFrom',wrap('n__s',F('n__0'),k+1))))
            assert t==expected,(name,k,'family endpoint mismatch')
        assert steps==r['finite_replay']['steps']
        output.append(dict(benchmark=r['benchmark'],passes=k+1,steps=steps,family_endpoints=True))
        # Meaningful rejection control: an invalid one-based position at the first step.
        bad=copy.deepcopy(w);rule,_=V.pair(bad['loop'][0][0]);bad['loop'][0][0]=f'(r{rule},999)'
        first_count=len(w['stem'])+sum(len(word)*n for word,n in zip(w['loop'],r['full_pass_counts'][0]))
        try:list(V.passes(bad,rules,sig,[r['full_pass_counts'][0]],None if choices is None else choices[:first_count]))
        except ValueError:negative.append(dict(benchmark=r['benchmark'],invalid_position_rejected=True))
        else:raise AssertionError('Invalid position accepted')
    aux=registry['auxiliary'];p=ROOT/aux['witness'];assert H(p)==aux['witness_sha256']
    bp=ROOT/aux['benchmark'];assert H(bp)==aux['benchmark_sha256'];sig,rules=V.ari(bp);w=json.loads(p.read_text())
    for k,(t,n) in enumerate(V.passes(w,rules,sig,[[1]]*128)):
        focus=t
        for _ in range(k+1):focus=focus[2][1]
        assert focus==F('from',wrap('s',F('0'),k+1))
    return dict(current_original_witnesses=output,current_original_count=len(output),missing_current_original_count=len(registry['originals'])-len(output),negative_controls=negative,auxiliary_steps=n,limits='Finite replay and exact endpoint families checked; universal validity uses the documented ground-cycle/context closure or induction, not finite sampling alone. No CeTA/solver execution.')

if __name__=='__main__':print(json.dumps(audit(),indent=2))
