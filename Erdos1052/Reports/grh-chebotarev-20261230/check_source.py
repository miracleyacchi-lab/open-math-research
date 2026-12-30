"""Source-level checks only. No Lean elaboration or kernel verification."""
from pathlib import Path
import sys, hashlib, json, re
if not __debug__:
    raise RuntimeError("assertions required")
root=Path(sys.argv[1])
expected=Path(__file__).with_name("upstream.sha256")
def read(p):
    return (root/p).read_bytes()
for line in expected.read_text().splitlines():
    digest,p=line.split()
    assert hashlib.sha256(read(p)).hexdigest()==digest,p
print("matched pinned source hashes",len(expected.read_text().splitlines()))
cc=read("Challenge.lean").decode()
main=read("Results/Main.lean").decode()
cfg=json.loads(read("comparator.json"))
prefix="Results/Clauses/GaloisRepresentations/Artin/"
st=read(prefix+"Statement.lean").decode()
proof=read(prefix+"Conductor.lean").decode()
ar=read(prefix+"Main.lean").decode()
assert hashlib.sha256(read("Challenge.lean")).hexdigest()=="7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
assert hashlib.sha256(read("comparator.json")).hexdigest()=="ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e"
assert cfg["solution_module"]=="Results.All" and cfg["challenge_module"]=="Challenge"
assert sorted(cfg['permitted_axioms'])==sorted(['propext','Quot.sound','Classical.choice'])
assert len(cfg['theorem_names'])==3858
print('MIT-published pair matched, target count',len(cfg['theorem_names']))
def norm(s):return " ".join(s.split())
for name in ["riemann_hypothesis_standard_and_pairs","artin_type_implies_artin"]:
    assert "Results."+name in cfg["theorem_names"]
    def extract(s):
        a="theorem "+name+" :"
        assert s.count(a)==1
        return norm(s.split(a)[1].split(":=")[0])
    assert extract(cc)==extract(main)
    print("theorem statement match (whitespace normalized)",name)
for name in ("ArtinConjectureAndRiemannHypothesis","Correspondence"):
    def block(s,token):
        i=s.index(token)
        return norm(s[i:].split("\n\n")[0])
    t=block(st,"def "+name+" : Prop :=")
    assert t in norm(cc)
    print("definition match (whitespace normalized)",name)
assert t.split(" := ")[1].split(" ∧ ")[5]=="ArtinConjectureAndRiemannHypothesis"
assert "MainClauses.ArithmeticGeometry.artin_correspondence_holds" in main
assert "lFunction s_roots s_sums" in ar
assert "theorem lFunction " in proof and "rw [pl, eL] at f4" in proof
assert "f, f1, f2, f3, fun s hs => by simpa using f4 s hs" in proof
assert "have ph := weil.phi (ptV k v)" in proof
assert "Ideal.absNorm v.asIdeal from ph.2.2.2" in proof
assert "1 / 2 < s.re → f s ≠ 0" in st
for source in [main,st,proof,ar]:
    assert not re.search(r"\b(sorry|admit)\b",source)
print("proof locations located, no sorry/admit tokens in the four selected solution files")
print("This is a text/hash audit. No inference that dependencies or new code passed the kernel.")
