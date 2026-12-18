"""Regenerate shared-assembly Lean from an earlier same-parity receiver.
This only generates drafts. Rebuild and kernel-check each emitted module.
The final receiver 14 needs a different shape; this program rejects it.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt", type=Path)
p.add_argument("same_parity_proofs", type=Path)
p.add_argument("previous_prefix", type=Path)
p.add_argument("--receiver", required=True, choices=range(8, 14), type=int)
p.add_argument("--wave", required=True, type=int)
p.add_argument("--type-wave", required=True, type=int, help="wave of same-parity templates")
p.add_argument("--out", required=True, type=Path)
a = p.parse_args()
data = a.receipt.read_bytes()
assert hashlib.sha256(data).hexdigest() == "ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
r = json.loads(data)
g, old = a.receiver, a.receiver - 2
units = lambda h: [i for i,s in enumerate(r["receivers"][h]["slots"]) if not any(t["combination"] is not None for t in s["tickets"])]
u, ou = units(g), units(old)
v = [i for i in range(39) if i not in u]
assert len(r["receivers"][g]["slots"]) == len(r["receivers"][old]["slots"]) == 39
assert r["owner_counts"][g-3:g+1] == r["owner_counts"][old-3:old+1]
a.out.mkdir(parents=True, exist_ok=True)
manual = lambda wd: (a.same_parity_proofs / f"SplitR{old}{wd}{a.type_wave}.lean").read_text()
template = lambda s: s.replace(f"Split{a.type_wave}", f"Split{a.wave}").replace(f"R{old}", f"R{g}").replace(f"r{old}", f"r{g}")
for part in ["Frames","JointRank","Close"]:
    s = template(manual(part))
    s = re.sub(rf"((?:R|Receiver){g}[A-Za-z]+){a.type_wave}(\b)", rf"\g<1>{a.wave}\2", s)
    if part == "Frames":
        s = re.sub(rf"\br{g}S([0-9]+)\b", lambda m: f"r{g}S{int(m[1])+2}", s)
        s = re.sub(r"(\bg=)([0-9]+)", lambda m: m[1]+str(int(m[2])+2), s)
        s = re.sub(rf"(r{g}Frames D )([0-9]+)", lambda m: m[1]+str(int(m[2])+2), s)
        ords = ["zero","one","two","three","four","five","six","seven","eight","nine","ten","eleven","twelve","thirteen"]
        s = re.sub(r"frames_("+"|".join(ords)+r")\b", lambda m: "frames_"+ords[ords.index(m[1])+2], s)
        s = re.sub(rf"r{g}_s([0-9]+)_disj", lambda m: f"r{g}_s{int(m[1])+2}_disj", s)
    elif part == "JointRank":
        s = s.replace(f"Fin {len(ou)} ⊕ Fin {39-len(ou)}", f"Fin {len(u)} ⊕ Fin {len(v)}")
        s = re.sub(rf"(r{g}_slots_inl \(s : Fin )[0-9]+", rf"\g<1>{len(u)}", s)
        s = re.sub(rf"(r{g}_slots_inr \(s : Fin )[0-9]+", rf"\g<1>{len(v)}", s)
        vals = ["Sum.inl "+str(u.index(i)) if i in u else "Sum.inr "+str(v.index(i)) for i in range(39)]
        s = re.sub(r"#\[Sum\.inl 0[^\]]+\]", "#["+",".join(vals)+"]", s)
        s = re.sub(rf"(ThirdFrame|commonJointMatrix|full_segmented_third|common_joint_surj|commonThirdPoly) {old}\b", rf"\g<1> {g}", s)
    else:
        s = re.sub(r"\b(E|Free)([0-9]+)\b",lambda m:m[1]+str(int(m[2])+2),s)
        s = re.sub(rf"\bR{g}(E|Free)([0-9]+)\b",lambda m:f"R{g}{m[1]}{int(m[2])+2}",s)
        s = s.replace(f"{old} : Fin 15", f"{g} : Fin 15").replace(f"x {old})", f"x {g})").replace(f"x {old} =", f"x {g} =")
        s = s.replace(f"own{old}",f"own{g}").replace(f"receiver{old}",f"receiver{g}").replace(f"t.1≠{old}",f"t.1≠{g}")
        s = re.sub(rf"(ThirdFrame|ReceiverExport|common_receiver_export) {old}\b",rf"\g<1> {g}",s)
        ords=["zero","one","two","three","four","five","six","seven","eight","nine","ten","eleven","twelve","thirteen"]
        s = s.replace(f"frames_{ords[old]}",f"frames_{ords[g]}")
    (a.out / f"SplitR{g}{part}{a.wave}.lean").write_text(s)

prev = a.previous_prefix
name = re.fullmatch(r"SplitR(\d+)JointPrefix(\d+)\.lean", prev.name)
assert name and int(name[1]) == g-1
older_wave = int(name[2])
oldsrc = prev.read_text()
assert f"theorem receivers_prefix{g-1}" in oldsrc
sig = "receivers" + "".join(map(str,range(g+1))) + "_ready_common"
spaces = "RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178"
if older_wave != 178:
    spaces += f" RectangularH3.SmallWide.Split{older_wave}"
prefix = f"""import {prev.stem}
import SplitR{g}Close{a.wave}

namespace RectangularH3.SmallWide.Split{a.wave}
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open {spaces}

theorem open_receiver{g} : ReceiverOpen {g} := by
  obtain ⟨_,_,h⟩ := receiver{g}_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix{g} : ReceiverPrefix {g} :=
  extend_receiver_prefix receivers_prefix{g-1} {g} (by decide) open_receiver{g}

theorem {sig} :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤{g} → Nonempty (ReceiverReady roster next address y z g) :=
  ready_of_receiver_prefix receivers_prefix{g}

#print axioms {sig}
end RectangularH3.SmallWide.Split{a.wave}
"""
(a.out / f"SplitR{g}JointPrefix{a.wave}.lean").write_text(prefix)
