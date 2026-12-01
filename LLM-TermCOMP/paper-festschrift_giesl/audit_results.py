"""Recount the frozen cohort and recheck final certificates; never edit project data."""
import argparse, collections, hashlib, json, os, re, shutil, subprocess
from pathlib import Path
from datetime import datetime, timezone

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--project',type=Path,default=Path(__file__).resolve().parent.parent/'TRS_Standard')
    a.add_argument('--ceta',default='ceta',help='CeTA executable name on PATH or path (default: ceta)')
    x=a.parse_args(); root=x.project.resolve(); out=Path(__file__).resolve().parent/'evidence'
    executable=shutil.which(os.path.expanduser(x.ceta))
    if executable is None:
        a.error(f'CeTA executable not found or not executable: {x.ceta!r}; use --ceta PATH')
    x.ceta=Path(executable).resolve()
    out.mkdir(exist_ok=True)
    rows=[]
    for line in (root/'results/summary.md').read_text().splitlines():
        m=re.match(r'^\| ([^|]+\.ari) \| (proved-terminating|proved-nonterminating|unresolved|blocked|not-attempted) \|',line)
        if m: rows.append(m.groups())
    assert len(rows)==86 and len(dict(rows))==86
    counts=dict(collections.Counter(s for _,s in rows)); checked=[]
    for rel,status in rows:
        if not status.startswith('proved-'): continue
        p=Path(rel); folder=root/'results'/p.parent/p.stem
        cpf=folder/(p.stem+'-certificate.cpf.xml')
        log=folder/(p.stem+'-certificate-validation.log')
        old=json.loads(log.read_text()); inp=root/'TPDP-TRS_Standard'/rel
        assert sha(inp)==old.get('benchmark_sha256',old.get('original_sha256')),rel
        assert sha(cpf)==old['certificate_sha256'],rel
        cmd=[str(x.ceta),'--property','SN','--answer','YES' if status=='proved-terminating' else 'NO',str(cpf)]
        q=subprocess.run(cmd,cwd=root,capture_output=True,text=True,timeout=60)
        assert q.returncode==0 and q.stdout.strip()=='CERTIFIED',(rel,q.stdout,q.stderr)
        checked.append(dict(benchmark=rel,status=status,benchmark_sha256=sha(inp),certificate_sha256=sha(cpf),
            command=cmd,stdout=q.stdout,stderr=q.stderr,exit_code=q.returncode,
            historical_validation=str(log.relative_to(root)),
            input_correspondence='Historical exact-input check retained; unchanged input and certificate hashes checked anew.'))
    data=dict(timestamp_utc=datetime.now(timezone.utc).isoformat(),counts=counts,
        snapshot_sha256=sha(root/'TermCOMP2026-TRS_Standard.html'),
        summary_sha256=sha(root/'results/summary.md'),ceta_sha256=sha(x.ceta),
        scope='Editorial audit: recount, hash comparison and fresh CeTA checks; no solver search.',certificates=checked)
    (out/'results-audit.json').write_text(json.dumps(data,indent=2)+'\n')
    (out/'cohort.json').write_text(json.dumps([dict(benchmark=p,status=s) for p,s in rows],indent=2)+'\n')
    print(counts);print(len(checked),'certificates accepted; historical input/certificate hashes match')

if __name__=='__main__':main()
