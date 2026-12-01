import copy
import unittest
import nonterm_witness as V

F=lambda n,*args:('f',n,tuple(args))
class WitnessTests(unittest.TestCase):
    def setUp(self):
        self.signature={'a':0,'f':1}
        self.rules=[(F('a'),F('a')),(F('a'),F('f',F('a')))]
        self.rules=V.InputRules(self.rules, b'test fixture')
        self.w={'format_version':1,'input_sha256':self.rules.input_sha256,'rewriting_strategy':'no_strategy','start':'a','stem':['(r2,root)'],
                'loop':[['(r1,1)'],['(r2,1)']],'loop_prefix':'1'}
    def test_old_spellings_rejected_before_replay(self):
        for field, old in [('rewriting_strategy', 'rewriting strategy'),
                           ('loop_prefix', 'loop prefix')]:
            w=copy.deepcopy(self.w); w[old]=w.pop(field)
            with self.subTest(field=field), self.assertRaises(ValueError):
                list(V.passes(w,self.rules,self.signature,[]))
        w={**self.w,'rewriting_strategy':'no strategy'}
        with self.assertRaises(ValueError):
            list(V.passes(w,self.rules,self.signature,[]))

    def test_identity_before_replay(self):
        for field, values in [('format_version', [0, 2, True, 1.0, '1']),
                              ('input_sha256', ['0'*64, 'F'*64, 'invalid'])]:
            for value in values:
                with self.subTest(field=field,value=value), self.assertRaises(ValueError):
                    list(V.passes({**self.w, field:value}, self.rules, self.signature, []))
            missing=self.w.copy()
            del missing[field]
            with self.assertRaises(ValueError):
                list(V.passes(missing, self.rules, self.signature, []))

    def test_prefix_changes_only_between_complete_passes(self):
        outputs=list(V.passes(self.w,self.rules,self.signature,[[2,1],[3,1],[1,1]]))
        t=F('a')
        for _ in range(4):t=F('f',t)
        self.assertEqual(outputs[-1],(t,10))
    def test_wrong_prefix_rejected_semantically(self):
        self.w['loop_prefix']='root'
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.signature,[[2,1],[2,1]]))
    def test_wrong_position_rejected_semantically(self):
        self.w['loop'][0]=['(r1,root)']
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.signature,[[1,1]]))
    def test_first_block_cannot_be_skipped(self):
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.signature,[[0,1]]))
    def test_later_blocks_can_be_skipped(self):
        self.assertEqual(list(V.passes(self.w,self.rules,self.signature,[[2,0]]))[-1],(F('f',F('a')),3))
    def test_legacy_and_malformed_positions_rejected(self):
        for entry in ['r1','(r1,0)','(r1,1.0)','(r0,root)','(r1,-1)']:
            with self.subTest(entry=entry),self.assertRaises(ValueError):V.pair(entry)
        w=copy.deepcopy(self.w);del w['loop_prefix']
        with self.assertRaises(ValueError):V.schema(w,2)
    def test_non_linear_matching(self):
        rules=[(('f','g',(('v','X'),('v','X'))),F('a'))]
        with self.assertRaises(ValueError):V.step(F('g',F('a'),F('f',F('a'))),rules,1,())

class AnyPositionTests(unittest.TestCase):
    def setUp(self):
        self.sig={'a':0,'f':1}
        self.rules=[(F('a'),F('a')),(F('a'),F('f',F('a')))]
        self.rules=V.InputRules(self.rules, b'test fixture')
        self.w={'format_version':1,'input_sha256':self.rules.input_sha256,'rewriting_strategy':'no_strategy','start':'a','stem':[],
                'loop':[['(r2,any)']],'loop_prefix':'root'}
    def test_any_changes_position_within_one_pass(self):
        out=list(V.passes(self.w,self.rules,self.sig,[[3]],choices=[[],[1],[1,1]]))
        self.assertEqual(out[-1],(F('f',F('f',F('f',F('a')))),3))
    def test_document_example_prefixed_any(self):
        self.w['loop_prefix']='1'
        out=list(V.passes(self.w,self.rules,self.sig,[[1]]*4,choices=[[],[1],[1,1],[1,1,1]]))
        self.assertEqual(out[-1][1],4)
    def test_any_is_not_exempt_from_prefix(self):
        self.w['loop']=[['(r1,any)']];self.w['loop_prefix']='1'
        with self.assertRaisesRegex(ValueError,'outside'):
            list(V.passes(self.w,self.rules,self.sig,[[1],[1]],choices=[[],[]]))
    def test_any_requires_replay_choices(self):
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.sig,[[1]]))
    def test_any_choice_must_be_applicable(self):
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.sig,[[1],[1]],choices=[[],[]]))
    def test_choice_count_and_precise_membership(self):
        for choices in [[],[[],[]],[[0]]]:
            with self.subTest(choices=choices),self.assertRaises(ValueError):
                list(V.passes(self.w,self.rules,self.sig,[[1]],choices=choices))
        self.w['loop']=[['(r2,root)']]
        with self.assertRaises(ValueError):list(V.passes(self.w,self.rules,self.sig,[[1]],choices=[[1]]))
    def test_any_not_allowed_as_prefix_or_regex(self):
        self.w['loop_prefix']='any'
        with self.assertRaises(ValueError):V.schema(self.w,2)
        for label in ['(r1,1*)','(r1,[1,2])','(r1,ANY)']:
            with self.assertRaises(ValueError):V.pair(label)

class AdditionalConstantTests(unittest.TestCase):
    def setUp(self):
        self.sig = {'f': 1, 'b': 0, 'Declared': 0}
        x = ('v', 'x')
        self.rules = V.InputRules([(F('f', x), F('f', F('f', x))),
                                   (F('b'), F('b'))], b'unchanged input')
        self.w = {'format_version': 1, 'input_sha256': self.rules.input_sha256,
                  'rewriting_strategy': 'no_strategy', 'start': 'f(fresh)',
                  'stem': [], 'loop': [['(r1,root)']], 'loop_prefix': 'root'}

    def test_ari_input_reserves_lowercase_variables(self):
        import tempfile
        from pathlib import Path
        raw = b'(format TRS)\n(fun f 1)\n(rule (f x) (f (f x)))\n'
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'input.ari'
            path.write_bytes(raw)
            sig, rules = V.ari(path)
            w = {**self.w, 'input_sha256': rules.input_sha256}
            self.assertEqual(list(V.passes(w, rules, sig, [[1]]))[-1][1], 1)
            with self.assertRaises(ValueError):
                list(V.passes({**w, 'start': 'f(x)'}, rules, sig, [[1]]))
            self.assertEqual(path.read_bytes(), raw)

    def test_constant_survives_substitution_without_mutating_input(self):
        sig, rules, digest = self.sig.copy(), tuple(self.rules), self.rules.input_sha256
        out = list(V.passes(self.w, self.rules, self.sig, [[1], [1]]))
        self.assertEqual(out[-1], (F('f', F('f', F('f', F('fresh')))), 2))
        self.assertEqual(self.sig, sig)
        self.assertEqual(tuple(self.rules), rules)
        self.assertEqual(self.rules.input_sha256, digest)

    def test_variables_cannot_be_read_as_fresh_constants(self):
        for name in ['x', 'X', '_X']:
            with self.subTest(name=name), self.assertRaises(ValueError):
                list(V.passes({**self.w, 'start': 'f(' + name + ')'},
                              self.rules, self.sig, [[1]]))

    def test_declared_uppercase_constant_still_works(self):
        out = list(V.passes({**self.w, 'start': 'f(Declared)'},
                            self.rules, self.sig, [[1]]))
        self.assertEqual(out[-1][0], F('f', F('f', F('Declared'))))

    def test_no_new_function_or_changed_arity(self):
        for start in ['new(b)', 'f(fresh(b))', 'b(fresh)', 'f', 'f(b,b)']:
            with self.subTest(start=start), self.assertRaises(ValueError):
                list(V.passes({**self.w, 'start': start}, self.rules, self.sig, []))

    def test_fresh_constant_does_not_match_an_input_constant(self):
        w = {**self.w, 'start': 'fresh', 'loop': [['(r2,root)']]}
        with self.assertRaises(ValueError):
            list(V.passes(w, self.rules, self.sig, [[1]]))

    def test_any_still_respects_prefix_with_fresh_constants(self):
        w = {**self.w, 'loop': [['(r1,any)']], 'loop_prefix': '1'}
        out = list(V.passes(w, self.rules, self.sig, [[1], [1]], choices=[[], [1]]))
        self.assertEqual(out[-1][1], 2)
        with self.assertRaises(ValueError):
            list(V.passes(w, self.rules, self.sig, [[1], [1]], choices=[[], []]))

    def test_malformed_start_rejects_cleanly(self):
        for start in ['', 'f(', 'f(b', 'f()', 'f(b,)']:
            with self.subTest(start=start), self.assertRaises(ValueError):
                V.parse(start, self.sig)

class QuotedSymbolTests(unittest.TestCase):
    def test_three_reported_examples_replay_like_unquoted_terms(self):
        from pathlib import Path
        examples = Path(__file__).resolve().parents[2] / 'nonterm-witness/examples'
        cases = [
            ('recpair', 'f(|0|,s(s(s(|0|))))', [],
             [['(r2,root)'], ['(r1,root)']], 'root', [[1, 2*k+2] for k in range(4)]),
            ('loop-trs', 'f(s(|0|),s(|1|),s(h))', [],
             [['(r1,root)', '(r2,1.1.1)', '(r3,1.2.1)']], '1', [[1]]*4),
            ('nonloop', 'f(true,s(|0|),|0|)', [],
             [['(r1,root)', '(r5,3)', '(r6,2)'], ['(r4,1)'], ['(r2,1)']], 'root', [[1, k, 1] for k in range(4)]),
        ]
        for name, start, stem, loop, prefix, counts in cases:
            with self.subTest(example=name):
                sig, rules = V.ari(examples / (name + '.ari'))
                w = {'format_version': 1, 'input_sha256': rules.input_sha256,
                     'rewriting_strategy': 'no_strategy', 'start': start,
                     'stem': stem, 'loop': loop, 'loop_prefix': prefix}
                plain = {**w, 'start': start.replace('|0|', '0').replace('|1|', '1')}
                expected = list(V.passes(plain, rules, sig, counts))
                self.assertGreater(expected[-1][1], 0)
                self.assertEqual(list(V.passes(w, rules, sig, counts)), expected)

    def test_quoted_function_and_delimiters_are_single_symbols(self):
        import tempfile
        from pathlib import Path
        raw = b'(format TRS)\n(fun |f(;), name| 1)\n(fun |a,b| 0)\n(rule (|f(;), name| x) (|f(;), name| x)) ; comment\n'
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'quoted.ari'; p.write_bytes(raw)
            sig, rules = V.ari(p)
            t = V.parse('|f(;), name|(|a,b|)', sig)
            self.assertEqual(t, F('f(;), name', F('a,b')))
            self.assertEqual(V.step(t, rules, 1, ()), t)
            self.assertEqual(p.read_bytes(), raw)

    def test_quoting_does_not_bypass_arity_or_groundness_checks(self):
        for term in ['|f|', '|0|(0)', '|new|(0)', '|X|', '|x|']:
            with self.subTest(term=term), self.assertRaises(ValueError):
                V.parse(term, {'f': 1, '0': 0}, variables={'x'})
        self.assertEqual(V.parse('|fresh|', {}), V.parse('fresh', {}))

    def test_unclosed_or_adjacent_quoted_names_reject(self):
        for term in ['|0', 'f(|0)', '|0||0|', '|f|extra(0)']:
            with self.subTest(term=term), self.assertRaises(ValueError):
                V.parse(term, {'f': 1, '0': 0})

if __name__=='__main__':unittest.main()
