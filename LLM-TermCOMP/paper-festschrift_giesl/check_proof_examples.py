"""Recheck the three proof studies without modifying benchmark artifacts."""
import argparse, hashlib, json, os, platform, re, shutil, subprocess
import xml.etree.ElementTree as ET
from pathlib import Path
from datetime import datetime, timezone

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def ari(p):
    tokens=iter(re.findall(r'\|[^|]*\||[()]|[^\s()]+',re.sub(r';[^\n]*','',p.read_text())))
    def read(t):
        if t!='(':return t.strip('|')
        out=[]
        for t in tokens:
            if t==')':return out
            out.append(read(t))
        raise ValueError('unclosed expression')
    forms=[read(t) for t in tokens]; sig={f[1]:int(f[2]) for f in forms if f[0]=='fun'}
    def term(t):
        if isinstance(t,list):return (t[0],tuple(term(a) for a in t[1:]))
        return (t,()) if t in sig else ('VAR',t)
    return sig,[(term(f[1]),term(f[2])) for f in forms if f[0]=='rule']
def xmlterm(e):
    if e.tag=='var':return ('VAR',e.text)
    assert e.tag=='funapp'
    return (e.findtext('name'),tuple(xmlterm(x) for x in e if x.tag!='name'))
def canon(rule):
    names={}
    def rec(t):
        if t[0]=='VAR':return ('VAR',names.setdefault(t[1],len(names)))
        return (t[0],tuple(map(rec,t[1])))
    return tuple(map(rec,rule))
def check_signature(t,sig):
    if t[0]=='VAR':return
    assert t[0] in sig and len(t[1])==sig[t[0]]
    for a in t[1]:check_signature(a,sig)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--project',type=Path,required=True);ap.add_argument('--ceta',default='ceta',help='CeTA executable name on PATH or path (default: ceta)');args=ap.parse_args()
    root=args.project.expanduser().resolve();out=Path(__file__).resolve().parent/'evidence'
    executable=shutil.which(os.path.expanduser(args.ceta))
    if executable is None:
        ap.error(f'CeTA executable not found or not executable: {args.ceta!r}; use --ceta PATH')
    ceta=Path(executable).resolve()
    # Record executable identity for provenance, without pinning a platform build.
    try:
        ceta_sha256=sha(ceta)
        version_run=subprocess.run([str(ceta),'--version'],capture_output=True,text=True,timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        ap.error(f'Cannot query CeTA version at {ceta}: {exc}')
    version=version_run.stdout.strip()
    if version_run.returncode!=0:
        ap.error(f'CeTA --version failed (exit {version_run.returncode}): '
                 f'{version_run.stderr.strip() or version}')
    if version!='3.9':
        ap.error(f'CeTA 3.9 is required; --version returned {version!r}')
    results=[]
    for rel,answer in [('AProVE_09_Inductive/gcdhard','YES'),('AProVE_06/div_notTermin','NO'),('EEG_IJCAR_12/emmes-nonloop-ex7_4','NO')]:
        name=Path(rel).name;inp=root/'TPDP-TRS_Standard'/f'{rel}.ari';cpf=root/'results'/rel/f'{name}-certificate.cpf.xml'
        sig,rules=ari(inp);tree=ET.parse(cpf).getroot();trs=tree.find('input/trsInput');assert trs is not None
        assert [x.tag for x in trs]==['trs'], 'Unexpected strategy or input restriction'
        table={e.findtext('index'):e.find('rule') for e in tree.findall('lookupTables/ruleTable/indexToRule')}
        selected=[table[e.text] if e.tag=='ruleIndex' else e for e in trs.find('trs/rules')]
        assert all(e.tag=='rule' for e in selected)
        certified=[tuple(xmlterm(x) for x in r) for r in selected]
        assert list(map(canon,rules))==list(map(canon,certified))
        for pair in certified:
            for t in pair:check_signature(t,sig)
        cmd=[str(ceta),'--property','SN','--answer',answer,str(cpf)]
        run=subprocess.run(cmd,capture_output=True,text=True,timeout=60)
        assert run.returncode==0 and run.stdout.strip()=='CERTIFIED',(rel,run.stdout,run.stderr)
        results.append(dict(benchmark=str(inp),input_sha256=sha(inp),certificate=str(cpf),certificate_sha256=sha(cpf),rule_count=len(rules),input_check='All original rules in order, modulo alpha-renaming; symbol arities; no strategy/start restriction',command=cmd,exit_code=run.returncode,stdout=run.stdout,stderr=run.stderr))
    controls=[]
    for cpf in sorted((root/'results/session-2026-10-19-gcdhard-main').glob('gcdhard-*-negative-control.cpf.xml')):
        cmd=[str(ceta),'--property','SN','--answer','YES',str(cpf)];run=subprocess.run(cmd,capture_output=True,text=True,timeout=60)
        assert run.returncode!=0 and run.stdout.strip()!='CERTIFIED'
        controls.append(dict(certificate=str(cpf),sha256=sha(cpf),command=cmd,exit_code=run.returncode,stdout=run.stdout,stderr=run.stderr))
    assert len(controls)==4
    result=dict(timestamp_utc=datetime.now(timezone.utc).isoformat(),scope='Targeted proof review; not an update of the frozen experimental cohort',ceta_version=version,ceta_sha256=ceta_sha256,ceta_executable=str(ceta),host_system=platform.system(),host_machine=platform.machine(),certificates=results,negative_controls=controls)
    (out/'proof-rigor-checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Three original-input certificates accepted; four negative controls rejected; exact input checks passed.')
if __name__=='__main__':main()
