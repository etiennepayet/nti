"""Position-aware TRS witness syntax and finite replay (not a nontermination decision procedure).

Positions are one-based; root is (). Prefix q**k is held fixed for an entire
pass, including all internal block repetitions. The stem is absolute.
This module intentionally does not implement SLD resolution.
"""
import hashlib
import re
from pathlib import Path


def position(s):
    if s == 'root':
        return ()
    if not isinstance(s, str) or not re.fullmatch(r'[1-9][0-9]*(?:\.[1-9][0-9]*)*', s):
        raise ValueError(f'Invalid position: {s!r}')
    return tuple(map(int, s.split('.')))


def pair(s):
    m = re.fullmatch(r'\(r([1-9][0-9]*),(any|root|[1-9][0-9]*(?:\.[1-9][0-9]*)*)\)', s) if isinstance(s, str) else None
    if not m:
        raise ValueError(f'Invalid rule/position pair: {s!r}')
    return int(m[1]), None if m[2] == "any" else position(m[2])


def schema(w, rule_count):
    if not isinstance(w, dict) or set(w) != {'format_version', 'input_sha256', 'rewriting_strategy', 'start', 'stem', 'loop', 'loop_prefix'}:
        raise ValueError('Expected the seven version 1 TRS fields')
    if type(w['format_version']) is not int or w['format_version'] != 1:
        raise ValueError('Unsupported witness format version')
    if not isinstance(w['input_sha256'], str) or not re.fullmatch('[0-9a-f]{64}', w['input_sha256']):
        raise ValueError('Invalid input_sha256')
    if w['rewriting_strategy'] != 'no_strategy':
        raise ValueError('Only unrestricted TRS rewriting is implemented')
    if not isinstance(w['start'], str) or not w['start']:
        raise ValueError('Expected a starting term string')
    if not isinstance(w['stem'], list) or not isinstance(w['loop'], list) or not w['loop']:
        raise ValueError('Expected a stem list and a nonempty loop list')
    position(w['loop_prefix'])
    for block in w['loop']:
        if not isinstance(block, list) or not block:
            raise ValueError('Loop blocks must be nonempty lists')
    for block in [w['stem']] + w['loop']:
        for entry in block:
            rule, _ = pair(entry)
            if rule > rule_count:
                raise ValueError('Rule outside the input rule table')


class InputRules(tuple):
    """Rules parsed from one input byte sequence, together with its SHA-256."""
    def __new__(cls, rules, raw):
        result = super().__new__(cls, rules)
        result.input_sha256 = hashlib.sha256(raw).hexdigest()
        return result


def symbol_tokens(text, delimiters, *, comments=False):
    """Keep bar-quoted symbols atomic, including embedded separators."""
    tokens = []
    at = 0
    while at < len(text):
        ch = text[at]
        if ch.isspace():
            at += 1
        elif comments and ch == ';':
            end = text.find('\n', at)
            at = len(text) if end < 0 else end + 1
        elif ch == '|':
            end = text.find('|', at + 1)
            if end < 0:
                raise ValueError('Unclosed bar-quoted symbol')
            tokens.append(text[at:end + 1])
            at = end + 1
        elif ch in delimiters:
            tokens.append(ch)
            at += 1
        else:
            end = at + 1
            while end < len(text) and not text[end].isspace() and text[end] not in delimiters + '|' + (';' if comments else ''):
                end += 1
            tokens.append(text[at:end])
            at = end
    return tokens


def symbol_name(token):
    return token[1:-1] if token.startswith('|') and token.endswith('|') else token


def ari(path):
    raw = Path(path).read_bytes()
    tokens = symbol_tokens(raw.decode('utf-8'), '()', comments=True)
    at = 0
    def expr():
        nonlocal at
        tok = tokens[at]; at += 1
        if tok != '(':
            return symbol_name(tok)
        out = []
        while tokens[at] != ')':
            out.append(expr())
        at += 1
        return out
    forms = []
    while at < len(tokens):
        forms.append(expr())
    signature = {x[1]: int(x[2]) for x in forms if x[0] == 'fun'}
    def term(x):
        if isinstance(x, str):
            return ('f', x, ()) if x in signature else ('v', x)
        return ('f', x[0], tuple(map(term, x[1:])))
    rules = [(term(x[1]), term(x[2])) for x in forms if x[0] == 'rule']
    for l, r in rules:
        check_term(l, signature); check_term(r, signature)
    return signature, InputRules(rules, raw)


def parse(s, signature, *, variables=()):
    """Parse a ground start term without changing the input signature.

    Undeclared nullary names matching [a-z][A-Za-z0-9_]* are fresh
    constants, unless reserved as input-rule variables. Declared symbols
    retain their arities. Other undeclared names and new functions reject.
    """
    tokens = symbol_tokens(s, '(),')
    at = 0
    extended = dict(signature)
    variables = set(variables)

    def peek():
        return tokens[at] if at < len(tokens) else None

    def term():
        nonlocal at
        name = peek()
        if name is None or name in ('(', ')', ','):
            raise ValueError('Expected symbol')
        name = symbol_name(name)
        at += 1
        children = []
        applied = peek() == '('
        if applied:
            at += 1
            children.append(term())
            while peek() == ',':
                at += 1
                children.append(term())
            if peek() != ')':
                raise ValueError('Expected closing parenthesis')
            at += 1
        if name not in signature:
            if applied:
                raise ValueError('Additional symbols must be constants')
            if name in variables or not re.fullmatch(r'[a-z][A-Za-z0-9_]*', name):
                raise ValueError('Expected a ground term: undeclared name is not an allowed additional constant')
            extended[name] = 0
        return ('f', name, tuple(children))

    result = term()
    if at != len(tokens):
        raise ValueError('Trailing term text')
    check_term(result, extended)
    return result


def rule_variables(rules):
    """Names reserved as variables in the actual input rules."""
    names = set()
    def visit(t):
        if t[0] == 'v':
            names.add(t[1])
        else:
            for child in t[2]:
                visit(child)
    for left, right in rules:
        visit(left)
        visit(right)
    return names


def check_term(t, signature):
    if t[0] == 'v':
        return
    if t[1] not in signature or len(t[2]) != signature[t[1]]:
        raise ValueError(f'Wrong symbol/arity: {t[1]}')
    for child in t[2]:
        check_term(child, signature)


def match(l, t, env):
    if l[0] == 'v':
        if l[1] in env:
            return env[l[1]] == t
        env[l[1]] = t
        return True
    return t[0] == 'f' and l[1] == t[1] and len(l[2]) == len(t[2]) and all(match(a, b, env) for a, b in zip(l[2], t[2]))


def subst(t, env):
    return env[t[1]] if t[0] == 'v' else ('f', t[1], tuple(subst(a, env) for a in t[2]))


def step(t, rules, rule, pos):
    if not 1 <= rule <= len(rules):
        raise ValueError('Unknown rule')
    if pos:
        i = pos[0] - 1
        if t[0] != 'f' or i < 0 or i >= len(t[2]):
            raise ValueError('Position outside term')
        children = list(t[2]); children[i] = step(children[i], rules, rule, pos[1:])
        return ('f', t[1], tuple(children))
    lhs, rhs = rules[rule-1]; env = {}
    if not match(lhs, t, env):
        raise ValueError(f'Rule r{rule} does not match at recorded position')
    return subst(rhs, env)


def passes(w, rules, signature, counts, choices=None):
    """Replay complete passes. For any, require explicit absolute position choices.

    If supplied, choices contains one position for EVERY executed step, including
    precise entries and the stem. Membership and applicability are checked.
    No greedy search is substituted for the existential witness semantics.
    """
    schema(w, len(rules))
    if w['input_sha256'] != getattr(rules, 'input_sha256', None):
        raise ValueError('Witness SHA-256 does not match the input')
    t = parse(w['start'], signature, variables=rule_variables(rules)); steps = 0
    chosen = iter(choices) if choices is not None else None
    def execute(entry, prefix):
        nonlocal t, steps
        r, p = pair(entry)
        if chosen is None:
            if p is None:
                raise ValueError('any requires explicit position choices for finite replay')
            actual = prefix + p
        else:
            try: actual = tuple(next(chosen))
            except StopIteration: raise ValueError('Missing position choice') from None
            if any(type(i) is not int or i < 1 for i in actual):
                raise ValueError('Invalid concrete position choice')
            if p is None:
                if actual[:len(prefix)] != prefix:
                    raise ValueError('any choice outside the current prefixed subterm')
            elif actual != prefix + p:
                raise ValueError('Choice disagrees with precise position')
        t = step(t, rules, r, actual); steps += 1
    for entry in w['stem']: execute(entry, ())
    q = position(w['loop_prefix'])
    for k, exponents in enumerate(counts):
        if len(exponents) != len(w['loop']) or any(type(e) is not int or e < 0 for e in exponents) or exponents[0] == 0:
            raise ValueError('Invalid block repetition counts')
        prefix = q * k
        for block, repetitions in zip(w['loop'], exponents):
            for _ in range(repetitions):
                for entry in block: execute(entry, prefix)
        yield t, steps
    if chosen is not None:
        sentinel = object()
        if next(chosen, sentinel) is not sentinel:
            raise ValueError('Unused position choices')
