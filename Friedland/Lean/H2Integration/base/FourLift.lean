import RectSmall
import FourAction
import CaseFour
namespace ResearchVerification.Friedland.RectH2.BinaryExtension
open _root_.Friedland.Binary
open Matrix _root_.Friedland.Binary _root_.Friedland.Binary.Four
open scoped BigOperators

theorem modular_right_inverse_lift {Q D : Type*} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime]
    (A : Matrix Q D ℤ) (B : Matrix D Q ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C₀ := A * B
  have hp : ((C₀.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C₀.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C₀ = A * B from rfl,
      Matrix.map_mul, h, Matrix.det_one]
  have hn : C₀.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hp
    exact zero_ne_one hp
  have hu : IsUnit (C₀.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C₀.det : ℂ) ≠ 0
    exact_mod_cast hn
  have hs : Function.Surjective (C₀.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

theorem surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod 2,
      (A.map (Int.castRingHom (ZMod 2))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M : Matrix Q D (ZMod 2) := A.transpose.map (Int.castRingHom (ZMod 2))
  have hind : LinearIndependent (ZMod 2) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod 2))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 2) (Q → ZMod 2) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod 2))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod 2)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift 2 A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H

theorem certificate (b c r : ℕ) (P : Table) (l op : ℕ)
    (hw : 0 < 3*(b*c)) (hc : _root_.Friedland.Binary.Four.check 3 b c r P l op=true) :
    ComplexWitness b c r := by
  classical
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0 < 2)
  let w : ℂ := (d-1)/2
  have hw' : w^2+w+1=0 := by
    unfold w
    linear_combination hd/4
  have hs := surjective (mat 3 b c r P) (_root_.Friedland.Binary.Four.kernel 3 b c r P l op hw hc)
  have hp : joined P r=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  let X := fun (t : Fin r) (i : Fin 3) =>
    factor w (point P.a0 t.val).1 (point P.a1 t.val).1 i.val
  let Y := fun (t : Fin r) (j : Fin b) =>
    factor w (point P.a0 t.val).2.1 (point P.a1 t.val).2.1 j.val
  let Z := fun (t : Fin r) (k : Fin c) =>
    factor w (point P.a0 t.val).2.2 (point P.a1 t.val).2.2 k.val
  let e := _root_.Friedland.Binary.index 3 b c r
  let q := axis 3 b c
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨v,hv⟩ := _root_.Friedland.Binary.Four.unpack (jac 3 b c r P.a0) (jac 3 b c r P.a1) (jac 3 b c r P.both)
    w hw' hs (fun u => T (q.symm u).1 (q.symm u).2.1 (q.symm u).2.2)
  refine ⟨fun t i => v (e (t,.inl i)),fun t j => v (e (t,.inr (.inl j))),
    fun t k => v (e (t,.inr (.inr k))),?_⟩
  intro i j k
  specialize hv (q (i,j,k))
  rw [Equiv.symm_apply_apply,← e.sum_comp,Fintype.sum_prod_type] at hv
  refine hv.trans (Finset.sum_congr rfl fun t _ => ?_)
  dsimp only [e,q]
  simp only [entries _ _ _ _ P hp w hw',Fintype.sum_sum_type,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold X Y Z
  ring

theorem edge12 : BoundedWitness 12 20 (expected 12 20) := by
  have he : expected 12 20=22 := by decide +kernel
  rw [he]
  exact bounded_of_complex (certificate 12 20 22 factors 1536 ops (by decide) pass)

theorem to12 (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hu : b ≤ 12) : BoundedWitness b c (expected b c) := by
  by_cases he : (b,c)=(12,20)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact edge12
  · exact GapBound.small b c hb hs hc hu he

theorem exact_remaining
    (H : ∀ b c : ℕ,13 ≤ b → b+1<c → c<2*b-3 →
      2*b < 3*(c-b)*(c-b-1) → ¬GapBound.Test b c →
      ComplexWitness b c (expected b c)) : H2Exact := by
  apply GapBound.exact_of_uncovered
  intro b c hb h₁ h₂ h₃ h₄ h₅
  rcases h₃ with h|h
  · exact H b c h h₁ h₂ h₄ h₅
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact complex_of_bounded edge12

end ResearchVerification.Friedland.RectH2.BinaryExtension
