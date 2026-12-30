import QRActualTerminalOverlapSumV5_2039

/- SOURCE ONLY. Literal terminal owner intersection gives the arm cap
   on the SAME enlarged Z and owner spaces, by codimension subadditivity.
   No pair-rank uniformity or separate geometric rank assumption. -/
namespace FAHall2039
open Module Submodule
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- If t distinct actual owner spaces inside a p-dimensional Z have
    zero intersection, each of codimension w, then g=p−w≤(t−1)w. -/
theorem qrTerminalOwnerArmBound2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {p w t r:ℕ}
    (ht:0<t) (tr:t≤r) (wp:w≤p)
    (Z:Submodule ℂ V) (Owner:Fin r→Submodule ℂ V)
    (dimZ:finrank ℂ ↥Z=p) (inc:∀i,Owner i≤Z)
    (dimOwner:∀i,finrank ℂ ↥(Owner i)=p-w)
    (terminal:∀s:Fin t↪Fin r,(⊤ ⊓ ⨅ j,Owner (s j))=⊥) :
    p-w≤(t-1)*w := by
  classical
  let s:Fin t↪Fin r:=Fin.castLEEmb tr
  have dead:(Z⊓⨅ j:Fin t,Owner (s j))=⊥:=by
    apply le_antisymm _ bot_le
    rw [←terminal s]
    exact inf_le_inf le_top le_rfl
  have cod:=qrFiniteOwnerCodimSum2039 Z (fun j:Fin t=>Owner (s j)) dead
  have each (j:Fin t):
      finrank ℂ ↥Z-finrank ℂ ↥(Z⊓Owner (s j))=w:=by
    rw [dimZ,inf_eq_right.mpr (inc (s j)),dimOwner]
    omega
  rw [dimZ] at cod
  have e (j:Fin t):p-finrank ℂ ↥(Z⊓Owner (s j))=w:=by
    rw [←dimZ]
    exact each j
  simp_rw [e] at cod
  have bound:p≤t*w:=by simpa using cod
  have split:t*w=(t-1)*w+w:=by
    calc
      _=(t-1+1)*w:=by rw [Nat.sub_add_cancel (by omega:1≤t)]
      _=_:=by rw [Nat.add_mul,one_mul]
  omega

#print axioms qrTerminalOwnerArmBound2039
end
end FAHall2039
