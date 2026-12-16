import PairOpenG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
variable {a b c : ℕ}

/-- Fixed old marks and exact matching data for an individual hard pair.
All pairs refer to the same a global first-axis indices and use the same
tilt parameter space; no pair-local parameter choices survive this step. -/
structure PairedOld (a b c : ℕ) where
  uH : ℕ
  vH : ℕ
  uL : ℕ
  vL : ℕ
  yH : Fin uH → Vec b
  zH : Fin vH → Vec c
  yL : Fin uL → Vec b
  zL : Fin vL → Vec c
  hyH : LinearIndependent ℂ yH
  hzH : LinearIndependent ℂ zH
  hyL : LinearIndependent ℂ yL
  hzL : LinearIndependent ℂ zL
  i : Fin a
  k : Fin a
  l : Fin a
  m : Fin a
  hk : k ≠ i
  hm : m ≠ l
  hdH : (b-uH)+(c-vH)=a-3
  hdL : (b-uL)+(c-vL)=a-1
  ystar : Vec b
  zstar : Vec c
  hnew : ystar ∉ oldSpace yL
  Hy : Vec b →ₗ[ℂ] ℂ
  Hz : Vec c →ₗ[ℂ] ℂ
  w : Vec b
  hwH : w ∈ oldSpace yH
  hwL : w ∈ oldSpace yL
  hHy : Hy w ≠ 0
  α : ℂ
  β : ℂ
  hα : α ≠ 0

def PairedOld.block (d : PairedOld a b c) :
    Matrix (Resid b c (Fin d.uH) (Fin d.vH) ⊕ Resid b c (Fin d.uL) (Fin d.vL))
      (Diff d.i d.k ⊕ Diff d.l d.m) (MvPolynomial (TiltPar a b c) ℂ) :=
  Matrix.fromBlocks (hardMatrix d.yH d.zH d.hyH d.hzH d.i d.k) 0
    (crossed d.i d.k d.Hy d.Hz d.α d.β (fun j => j.elim (qmap d.yL d.hyL d.ystar) 0)
      (fun j => j.elim 0 (qmap d.zL d.hzL d.zstar)))
    (hardMatrix d.yL d.zL d.hyL d.hzL d.l d.m)

theorem PairedOld.block_generic (d : PairedOld a b c) (ha : 4 ≤ a) :
    Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Surjective (d.block.map (eval p)).mulVec) :=
  pair_open d.yH d.zH d.yL d.zL d.hyH d.hzH d.hyL d.hzL d.i d.k d.l d.m d.hk d.hm ha
    (by simpa using d.hdH) (by simpa using d.hdL) d.ystar d.zstar d.hnew
    d.Hy d.Hz d.w d.hwH d.hwL d.hHy d.α d.β d.hα

theorem all_pair_blocks {T : Type*} [Fintype T] (d : T → PairedOld a b c) (ha : 4 ≤ a) :
    Contact.Generic (fun p : TiltPar a b c → ℂ => ∀ t,
      Function.Surjective ((d t).block.map (eval p)).mulVec) :=
  Contact.generic_forall (fun t => (d t).block_generic ha)
#print axioms all_pair_blocks
end
end RectangularH3.G59
