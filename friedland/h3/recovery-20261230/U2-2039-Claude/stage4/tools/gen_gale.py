#!/usr/bin/env python3
"""Generate Lean data/check modules for a Gale period-group certificate.

usage: gen_gale.py cert.json Name a b r k n h
Writes Name.lean (data), NameL.lean (local checks), NameG.lean (Gale checks),
NameGroup.lean (the M2TruePeriodGroup theorem).  The JSON comes from the
mod-251 computation (fields x, y, G, U, P, SEL, rows, W).
"""
import json, sys
P = 251
fn, name = sys.argv[1], sys.argv[2]
a, b, r, k, n, h = map(int, sys.argv[3:9])
C = json.load(open(fn))
x, y, G = C['x'], C['y'], C['G']
U, Pm, SEL, rows, W = C['U'], C['P'], C['SEL'], C['rows'], C['W']
B32 = 1 << 32
nloc = r + a + b
assert len(rows) == n * h

def pack(vals, w):
    v = 0
    for i, t in enumerate(vals):
        assert 0 <= t < (1 << w)
        v |= t << (w * i)
    return v

def packed_digits(vals):
    v = 0
    for i, t in enumerate(vals):
        assert 0 <= t < P
        v += t * (B32 ** i)
    return v

def tree(entries, lo, hi, var='i'):
    if hi - lo == 1:
        return hex(entries[lo])
    mid = (lo + hi) // 2
    return f"(if {var} < {mid} then {tree(entries, lo, mid)} else {tree(entries, mid, hi)})"

XP = pack([x[q][i] for q in range(r) for i in range(a)], 4)
YP = pack([y[q][j] for q in range(r) for j in range(b)], 4)
GP = pack([G[rr][t] for rr in range(k) for t in range(n)], 4)
SELP = pack([SEL[t][f] for t in range(n) for f in range(h)], 7)
RHOP = pack(rows, 12)
# U[t] is (b*a) x nloc ; packed column e over positions
UT = [packed_digits([U[t][pos][e] for pos in range(b * a)]) for t in range(n) for e in range(nloc)]
PT = [packed_digits([Pm[t][pos][f] for pos in range(b * a)]) for t in range(n) for f in range(h)]
WT = [packed_digits([W[c][l] for c in range(n * h)]) for l in range(n * h)]

hdr = """set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
ns = "namespace RectangularH3.ClaudeGale.%s\nopen RectangularH3.ClaudeGale Fast\n" % name

with open(f"{name}.lean", "w") as o:
    o.write("import ClaudeGaleFrame\n" + hdr + ns)
    o.write(f"def XP:ℕ:={hex(XP)}\ndef YP:ℕ:={hex(YP)}\ndef GP:ℕ:={hex(GP)}\n")
    o.write(f"def SELP:ℕ:={hex(SELP)}\ndef RHOP:ℕ:={hex(RHOP)}\n")
    o.write(f"def UT (i:ℕ):ℕ:=\n  {tree(UT, 0, len(UT))}\n")
    o.write(f"def PT (i:ℕ):ℕ:=\n  {tree(PT, 0, len(PT))}\n")
    o.write(f"def WT (i:ℕ):ℕ:=\n  {tree(WT, 0, len(WT))}\n")
    o.write(f"""def D:Data {a} {b} {r} {k} {n} {h} where
  x:=fun q i=>(XP >>> (4*(q.val*{a}+i.val)))%16
  y:=fun q j=>(YP >>> (4*(q.val*{b}+j.val)))%16
  G:=fun s t=>(GP >>> (4*(s.val*{n}+t.val)))%16
  nr:=by decide
  U:=fun t e=>UT (t.val*{nloc}+code e)
  P:=fun t f=>PT (t.val*{h}+f.val)
  sel:=fun t f=>
    let v:=(SELP >>> (7*(t.val*{h}+f.val)))%128
    (⟨v/{a}%{b},Nat.mod_lt _ (by decide)⟩,⟨v%{a},Nat.mod_lt _ (by decide)⟩)
  rho:=fun l=>
    let v:=(RHOP >>> (12*(l.1.val*{h}+l.2.val)))%4096
    (⟨v/{b*a}%{k},Nat.mod_lt _ (by decide)⟩,⟨v/{a}%{b},Nat.mod_lt _ (by decide)⟩,⟨v%{a},Nat.mod_lt _ (by decide)⟩)
  W:=fun l=>WT (l.1.val*{h}+l.2.val)
end RectangularH3.ClaudeGale.{name}
""")

def checks(kind, chunk):
    fname = f"{name}{kind}.lean"
    fn = "localOK" if kind == 'L' else "galeOK"
    with open(fname, "w") as o:
        o.write(f"import {name}\n" + hdr + ns)
        los = list(range(0, n, chunk))
        for lo in los:
            ln = min(chunk, n - lo)
            o.write(f"theorem {kind.lower()}{lo} : rangeOK ({fn} D) {lo} {ln}=true:=by decide +kernel\n")
        o.write(f"theorem all{kind} : ∀ t, {fn} D t=true:=by\n  rintro ⟨i,hi⟩\n")
        for lo in los:
            ln = min(chunk, n - lo)
            o.write(f"  by_cases h{lo}:i<{lo+ln}\n  · exact of_rangeOK {kind.lower()}{lo} i hi (by omega) (by omega)\n")
        o.write("  omega\n")
        o.write(f"#print axioms all{kind}\nend RectangularH3.ClaudeGale.{name}\n")

checks('L', 1)
checks('G', 1)
with open(f"{name}Group.lean", "w") as o:
    o.write(f"import {name}L\nimport {name}G\n" + hdr + ns)
    o.write(f"theorem grp : Gale.M2TruePeriodGroup6592135 {a} {b} {r} {k} {n}:=group D allL allG\n")
    o.write(f"#print axioms grp\nend RectangularH3.ClaudeGale.{name}\n")
print("ok", len(UT), len(PT), len(WT))
