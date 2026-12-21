"""Stage alternate Data alone from original unverified 520→552 Data.
Does not update baseline files, generator, queue, endpoint or receipt.
Usage: python emit_observer552_candidate.py <original Data.lean> <new directory>
"""
from pathlib import Path
import hashlib
import sys
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]); dst=Path(sys.argv[2])
assert src.name=='G29Temporal32At520_01LData.lean'
expected={p:s for s,p in (line.split() for line in (src.parent.parent/'SOURCE-SHA256').read_text().splitlines())}
src_hash=hashlib.sha256(src.read_bytes()).hexdigest()
assert expected['row-split/'+src.name]==src_hash
t=src.read_text()
needle='theorem checked_observer : obsOK=true := by decide +kernel'
assert t.count(needle)==1
generic=(here/'G29Observer552Candidate.lean').read_text()
generic=generic.split('namespace RectangularH3.Krylov.Observer552Candidate\n',1)[1].rsplit('end RectangularH3.Krylov.Observer552Candidate',1)[0].strip()
internal=r'''
def candidateObsOK : Bool := decide
  (shiftedPackedDot n 0 obsTape stateTape = momentsPacked+1009*observerCarry ∧
    observerCarry &&& carryMask = observerCarry ∧ momentsPacked &&& (stateMask%lim) = momentsPacked)

set_option profiler true in
theorem candidate_observer_numerical : candidateObsOK=true := by decide +kernel

theorem checked_observer : obsOK=true := by
  have h := of_decide_eq_true (show decide (_) = true from candidate_observer_numerical)
  unfold obsOK
  apply decide_eq_true
  refine ⟨?_, h.2.1, h.2.2⟩
  have hX (j : Nat) : X j = (stateTape >>> (1056*j)) % 2^1024 := by
    have hlim : lim = 2^1024 := by decide
    unfold X getState readTape
    rw [hlim]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 1024 ≤ 1056))
  have hO (j : Nat) : getObs j = (obsTape >>> (10*j)) % 1024 := rfl
  simp only [hX, hO]
  have hdot := h.1
  rw [shiftedPackedDot_eq_range] at hdot
  exact hdot
'''
dst.mkdir(exist_ok=False)
p=dst/src.name
p.write_text(t.replace(needle,generic+'\n'+internal))
assert all(old==new for old,new in zip([line for line in t.splitlines() if line.startswith('def ') and ' : Nat := 0x' in line],
                                      [line for line in p.read_text().splitlines() if line.startswith('def ') and ' : Nat := 0x' in line], strict=True))
(dst/'CANDIDATE.sha256').write_text(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n')
(dst/'ORIGINAL.sha256').write_text(f'{src_hash}  {src.name}\n')
print(f'Generated only: {p}')
