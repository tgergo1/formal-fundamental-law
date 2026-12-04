#!/usr/bin/env python3
"""Parse the consolidated text of the Fundamental Law and generate
FundamentalLaw/Generated/Census.lean: the index of provisions, every internal
cross-reference, every qualified-majority phrase and every cardinal-law reservation.

Usage: python3 scripts/extract.py            (run from the project root)
"""
import re, sys, json
SRC = 'source/alaptorveny_2026-10-01.txt'
OUT = 'FundamentalLaw/Generated/Census.lean'

t = open(SRC, encoding='utf-8').read()
cut = t.find('\nSzerkezet\nKeresés')   # the website's footer, if the page was saved whole
if cut != -1:
    t = t[:cut]
lines = t.split('\n')

ROM = {'I':1,'V':5,'X':10,'L':50}
def roman(s):
    v = 0
    for i, c in enumerate(s):
        x = ROM[c]
        v += -x if i + 1 < len(s) and ROM[s[i+1]] > x else x
    return v

# kinds: 0 = Foundation (A–U), 1 = Freedom and Responsibility (I–XXXI),
#        2 = The State (1–56), 3 = Closing and miscellaneous provisions (1–39)
def art_key(tok):
    """'S)' / 'XXVIII.' / '24.' -> (kind, number)"""
    if tok.endswith(')'):
        return (0, ord(tok[0]) - ord('A') + 1)
    if re.fullmatch(r'[IVXL]+\.', tok):
        return (1, roman(tok[:-1]))
    return (2, int(tok[:-1]))

H_ART = re.compile(r'^((?:[A-U]\)|[IVXL]+\.|\d+\.)) cikk ?(\d*)$')
H_CLOSE = re.compile(r'^(\d+)\.(\d*)$')
# a footnote number may follow the marker: "(3)10 Az …", "(4) 5 A címer …", "(9)55";
# it is never followed by a full stop, unlike a genuine leading number ("a) 3. és 4. cikkét")
P_PARA = re.compile(r'^\((\d+)\) ?(\d+(?=\s|$))?\s*(.*)$')
P_POINT = re.compile(r'^([a-z])\) ?(\d+(?=\s|$))?\s*(.*)$')

provisions = []   # dicts: kind, art, para, point, text, repealed
cur = None        # (kind, art)
cur_para = 0
in_closing = False
units = []        # (kind, art, para, point, text) for scanning references
started = False
for ln in lines:
    s = ln.strip()
    if s == 'ALAPVETÉS':
        started = True
    if not started or not s:
        continue
    if s.startswith('ZÁRÓ ÉS VEGYES'):
        in_closing = True
        continue
    m = H_ART.match(s)
    if m and not in_closing:
        cur = art_key(m.group(1)); cur_para = 0
        provisions.append(dict(kind=cur[0], art=cur[1], para=0, point=0, text='', repealed=False, header=True))
        continue
    if in_closing:
        m = H_CLOSE.match(s)
        if m:
            cur = (3, int(m.group(1))); cur_para = 0
            provisions.append(dict(kind=3, art=cur[1], para=0, point=0, text='', repealed=False, header=True))
            continue
        if s == '*':
            cur = None
            continue
    if cur is None:
        continue
    m = P_PARA.match(s)
    if m:
        cur_para = int(m.group(1))
        body = m.group(3)
        provisions.append(dict(kind=cur[0], art=cur[1], para=cur_para, point=0, text=body, repealed=(body == ''), header=False))
        units.append((cur[0], cur[1], cur_para, 0, body))
        continue
    m = P_POINT.match(s)
    if m and len(m.group(1)) == 1:
        pt = ord(m.group(1)) - ord('a') + 1
        body = m.group(3)
        provisions.append(dict(kind=cur[0], art=cur[1], para=cur_para, point=pt, text=body, repealed=(body == ''), header=False))
        units.append((cur[0], cur[1], cur_para, pt, body))
        continue
    # plain text belonging to the current article / paragraph
    units.append((cur[0], cur[1], cur_para, 0, s))
    for p in reversed(provisions):
        if (p['kind'], p['art']) == cur and p['para'] == cur_para and p['point'] == 0:
            p['text'] += (' ' if p['text'] else '') + s
            break

# an article header with no text and no paragraphs is repealed (e.g. closing point 15)
by_art = {}
for p in provisions:
    by_art.setdefault((p['kind'], p['art']), []).append(p)
for k, ps in by_art.items():
    if len(ps) == 1 and ps[0]['text'] == '':
        ps[0]['repealed'] = True

# ---------------------------------------------------------------- references
ARTTOK = r'(?:[IVXL]+|\d+)\.'
refs = []   # (src kind, art, para, point, tgt kind, art, para, point, raw)

def tgt_kind(tok, src_kind):
    return 1 if re.fullmatch(r'[IVXL]+\.', tok) else 2

LIST_SEP = r'(?:–|, | és a | és |, illetve | illetve | vagy a | vagy )'
PARA_LIST = re.compile(r'((?:\(\d+\)' + LIST_SEP + r'(?:a )?)*\(\d+\)) bekezdés\w*')
POINT_LIST = re.compile(r'^ ((?:[a-z]\)' + LIST_SEP + r')*[a-z]\)) pont')
ART_BEFORE = re.compile(r'(' + ARTTOK + r') cikk $')
ART_ANY = re.compile(r'((?:' + ARTTOK + r'(?: és a | és |, )(?:a )?)*' + ARTTOK + r') cikk')
PT_REF = re.compile(r'(\d+)(?:–(\d+))?\. pont')

def expand(lst, pat, conv):
    """'(2)–(5)' -> [2,3,4,5]; '(2), illetve (4)' -> [2,4]"""
    items = re.findall(pat + r'|–', lst)
    out = []; rng = False
    for it in items:
        if it == '–':
            rng = True; continue
        v = conv(it)
        if rng and out:
            out.extend(range(out[-1] + 1, v + 1)); rng = False
        else:
            out.append(v)
    return out

for (k, a, p, pt, txt) in units:
    if '1949. évi XX. törvény' in txt and k == 3:
        # references into the 1949 Constitution use '§' and are skipped by construction,
        # but its own '(n) bekezdés' citations must not be read as internal references
        txt = re.sub(r'1949\. évi XX\. törvény[^.;]*?§[^.;]*', ' ', txt)
        txt = re.sub(r'\d+(?:/[A-Z])?\. §[^.;]*?bekezdés\w*', ' ', txt)
    consumed = []
    for m in PARA_LIST.finditer(txt):
        paras = expand(m.group(1), r'\(\d+\)', lambda s: int(s[1:-1]))
        before = txt[:m.start()]
        am = ART_BEFORE.search(before)
        if am:
            tk = tgt_kind(am.group(1), k)
            ta = roman(am.group(1)[:-1]) if tk == 1 else int(am.group(1)[:-1])
            consumed.append((am.start(), am.end()))
        else:
            tk, ta = k, a
        pm = POINT_LIST.match(txt[m.end():])
        pts = expand(pm.group(1), r'[a-z]\)', lambda s: ord(s[0]) - 96) if pm else [0]
        raw = (am.group(0) if am else '') + m.group(0) + (pm.group(0) if pm else '')
        if len(paras) > 1 and pts != [0]:
            # "(2) és (3) bekezdés a) pontja" does not occur; keep simple
            pts = [0]
        for q in paras:
            for r in pts:
                refs.append((k, a, p, pt, tk, ta, q, r, raw.strip()))
    for m in ART_ANY.finditer(txt):
        if any(s <= m.start() < e or s < m.end() <= e for s, e in consumed):
            continue
        after = txt[m.end():m.end() + 3]
        toks = re.findall(ARTTOK, m.group(1))
        if re.match(r' \(\d', after):
            toks = toks[:-1]    # last one already handled with its paragraph
        for tok in toks:
            tk = tgt_kind(tok, k)
            ta = roman(tok[:-1]) if tk == 1 else int(tok[:-1])
            refs.append((k, a, p, pt, tk, ta, 0, 0, m.group(0)))
    if k == 3:
        for m in PT_REF.finditer(txt):
            lo = int(m.group(1)); hi = int(m.group(2) or lo)
            for q in range(lo, hi + 1):
                refs.append((k, a, p, pt, 3, q, 0, 0, m.group(0)))

# ---------------------------------------------------------------- thresholds
TH = [
    (r'a jelen lévő országgyűlési képviselők kétharmad', 2),   # two-thirds of those present
    (r'(?<!jelen lévő )országgyűlési képviselők kétharmad', 3),  # two-thirds of all
    (r'(?<!jelen lévő )országgyűlési képviselők több mint a fel(?:ének szavazata|e nem támogatja)', 1),  # absolute
    (r'a jelen lévő országgyűlési képviselők több mint a felének szavazat', 0),  # simple (default rule)
]
thresholds = []
for (k, a, p, pt, txt) in units:
    for pat, code in TH:
        for m in re.finditer(pat, txt):
            thresholds.append((k, a, p, pt, code))

# ---------------------------------------------------------------- cardinal laws
cardinal = []
seen = set()
for (k, a, p, pt, txt) in units:
    if re.search(r'[Ss]arkalatos törvény', txt) and (k, a, p) not in seen:
        seen.add((k, a, p)); cardinal.append((k, a, p))

# ---------------------------------------------------------------- named regimes
# Closing point 23 maps regimes declared under the 1949 Constitution onto "the Fundamental
# Law's provisions on" a named regime. Count where each name occurs.
TERMS = ['hadiállapot', 'szükségállapot', 'veszélyhelyzet',
         'rendkívüli állapot', 'megelőző védelmi helyzet', 'váratlan támadás']
def count(term, pred):
    return sum(len(re.findall(term, txt)) for (k, a, p, pt, txt) in units if pred(k, a))
term_rows = [(i, count(tm, lambda k, a: k < 3), count(tm, lambda k, a: (k, a) == (3, 23)))
             for i, tm in enumerate(TERMS)]

# "új Alkotmány" (a new Constitution): where is it mentioned?
new_const = [(k, a, p) for (k, a, p, pt, txt) in units if 'új Alkotmány' in txt]

# ---------------------------------------------------------------- emit Lean
def lst(rows, fmt):
    return '[\n  ' + ',\n  '.join(fmt(r) for r in rows) + '\n]' if rows else '[]'

prov_rows = [(p['kind'], p['art'], p['para'], p['point'], p['repealed']) for p in provisions]
n_rep = sum(1 for p in provisions if p['repealed'])
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('/-!\n# Census of the text (generated)\n\n'
            'GENERATED by `scripts/extract.py` from `' + SRC + '`. Do not edit by hand.\n\n'
            'Articles are identified by a part number and a number within the part:\n'
            'part 0 = Foundation (A = 1 … U = 21), part 1 = Freedom and Responsibility (I–XXXI),\n'
            'part 2 = The State (1–56), part 3 = Closing and miscellaneous provisions (1–39).\n'
            'Paragraph 0 means "the article as a whole", point 0 means "the paragraph as a whole";\n'
            'points a), b), … are numbered 1, 2, ….\n-/\n\n'
            'namespace FL.Census\n\n'
            'structure Loc where\n  part : Nat\n  art : Nat\n  para : Nat\n  point : Nat\nderiving Repr, DecidableEq, BEq\n\n'
            'structure Provision where\n  loc : Loc\n  repealed : Bool\nderiving Repr\n\n'
            'structure Ref where\n  src : Loc\n  tgt : Loc\nderiving Repr\n\n'
            '/-- A qualified-majority phrase found in the text. `kind`: 0 = more than half of those\n'
            'present, 1 = more than half of all MPs, 2 = two-thirds of those present, 3 = two-thirds of all. -/\n'
            'structure ThresholdPhrase where\n  loc : Loc\n  kind : Nat\nderiving Repr\n\n')
    f.write('/-- Every article, paragraph and point of the text (%d entries, %d of them empty/repealed). -/\n' % (len(prov_rows), n_rep))
    f.write('def provisions : List Provision := ' + lst(prov_rows, lambda r: '⟨⟨%d, %d, %d, %d⟩, %s⟩' % (r[0], r[1], r[2], r[3], 'true' if r[4] else 'false')) + '\n\n')
    f.write('/-- Every internal cross-reference found in the text (%d). -/\n' % len(refs))
    f.write('def refs : List Ref := ' + lst(refs, lambda r: '⟨⟨%d, %d, %d, %d⟩, ⟨%d, %d, %d, %d⟩⟩' % r[:8]) + '\n\n')
    f.write('/-- Every voting-threshold phrase found in the text (%d). -/\n' % len(thresholds))
    f.write('def thresholdPhrases : List ThresholdPhrase := ' + lst(thresholds, lambda r: '⟨⟨%d, %d, %d, %d⟩, %d⟩' % r) + '\n\n')
    f.write('/-- Every paragraph that reserves a matter to a cardinal law, or mentions one (%d). -/\n' % len(cardinal))
    f.write('def cardinalMentions : List Loc := ' + lst(cardinal, lambda r: '⟨%d, %d, %d, 0⟩' % r) + '\n\n')
    f.write('/-- Names of special legal orders: (index, occurrences in the body of the text,\n'
            'occurrences in closing point 23). Index: ' + ', '.join('%d = %s' % (i, tm) for i, tm in enumerate(TERMS)) + '. -/\n')
    f.write('def regimeNames : List (Nat × Nat × Nat) := ' + lst(term_rows, lambda r: '(%d, %d, %d)' % r) + '\n\n')
    f.write('/-- Paragraphs that mention "a new Constitution" (új Alkotmány). -/\n')
    f.write('def newConstitutionMentions : List Loc := ' + lst(new_const, lambda r: '⟨%d, %d, %d, 0⟩' % r) + '\n\n')
    f.write('end FL.Census\n')

if '-v' in sys.argv:
    names = {0: lambda n: chr(64 + n) + ')', 1: lambda n: 'R' + str(n), 2: lambda n: str(n) + '.', 3: lambda n: 'Z' + str(n)}
    def nm(k, a, p, pt): return names[k](a) + ('(%d)' % p if p else '') + (chr(96 + pt) if pt else '')
    print('provisions', len(provisions), 'repealed', [nm(p['kind'], p['art'], p['para'], p['point']) for p in provisions if p['repealed']])
    print('refs', len(refs))
    for r in refs: print('  ', nm(*r[:4]), '->', nm(*r[4:8]), '|', r[8])
    print('thresholds', len(thresholds), [(nm(*r[:4]), r[4]) for r in thresholds])
    print('terms', list(zip(TERMS, term_rows)))
    print('cardinal', len(cardinal), [nm(k, a, p, 0) for k, a, p in cardinal])
