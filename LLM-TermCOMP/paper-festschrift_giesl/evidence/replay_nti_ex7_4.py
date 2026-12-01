"""Replay NTI's unedited development export on the original cohort input.
Run: python3 paper-festschrift_giesl/evidence/replay_nti_ex7_4.py
Exporter invocation: java -jar nti.jar INPUT.ari -witness-json=OUTPUT.json
Exporter JAR SHA-256: 00f183630cbcb856795677d5c971760f0fd352003290ac48beb39e386b7ac970
"""
from pathlib import Path
import hashlib
import json
import sys

project = Path(__file__).resolve().parents[2] / 'TRS_Standard'
sys.path.insert(0, str(project / 'tools'))
from nonterm_witness import ari, parse, passes

source = project / 'TPDP-TRS_Standard/EEG_IJCAR_12/emmes-nonloop-ex7_4.ari'
assert hashlib.sha256(source.read_bytes()).hexdigest() == '61219a7da72adde58c46323adc2f19d5e01ec552a2b2fec5cc58d25338d82a32'
witness = json.loads(Path(__file__).with_name('nti-ex7_4.json').read_text())
archived = json.loads((project / 'results/EEG_IJCAR_12/emmes-nonloop-ex7_4/emmes-nonloop-ex7_4-nonterm-witness.json').read_text())
assert witness['start'] == 'f(true,nil)' and archived['start'] == 'f(true,cons(a,nil))'
assert {**archived, 'start': witness['start']} == witness
signature, rules = ari(source)
xs = parse('nil', signature)
a = parse('a', signature)
true = parse('true', signature)
previous = 0
for m, (endpoint, total) in enumerate(passes(witness, rules, signature, [(1,m,1) for m in range(100)])):
    xs = ('f', 'cons', (a, xs))
    assert endpoint == ('f', 'f', (true, xs))
    assert total - previous == 3*m + 14
    previous = total
assert m == 99 and total == 16250
print('Verified 100 phases, 16250 original-rule steps and all 100 endpoints.')
