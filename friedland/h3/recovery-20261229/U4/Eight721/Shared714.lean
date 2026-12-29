import Drop713
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance


variable {a b r:ℕ} {O:Type}
variable (u:PaperRawPairVars1716 a b r O→ℂ)

theorem ann714 (i j:Fin r) (z:Fin a×Fin b→ℂ)
    (zeros:rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i *ᵥ z=0) :
    (∑t:Fin a×Fin b,paperRawX1716 u i t.1*paperRawY1716 u j t.2*z t)=0 ∧
    (∑t:Fin a×Fin b,paperRawX1716 u j t.1*paperRawY1716 u i t.2*z t)=0:=by
  let H:=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i
  constructor
  · calc
      _ = ∑d:Fin b, paperRawY1716 u j d*(H *ᵥ z) (.inr (.inr d)):=by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single t.2]
        · change _= _ *((if t.2=t.2 then paperRawX1716 u i t.1 else 0)*_)
          rw [if_pos rfl];ring
        · intro d _ hd
          change _ *((if t.2=d then paperRawX1716 u i t.1 else 0)*_)=_
          rw [if_neg (Ne.symm hd),zero_mul,mul_zero]
        · simp
      _ = 0:=by unfold H;rw [zeros];apply Finset.sum_eq_zero;intro t _; exact mul_zero _
  · calc
      _ = ∑d:Fin a, paperRawX1716 u j d*(H *ᵥ z) (.inr (.inl d)):=by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single t.1]
        · change _= _ *((if t.1=t.1 then paperRawY1716 u i t.2 else 0)*_)
          rw [if_pos rfl];ring
        · intro d _ hd
          change _ *((if t.1=d then paperRawY1716 u i t.2 else 0)*_)=_
          rw [if_neg (Ne.symm hd),zero_mul,mul_zero]
        · simp
      _ = 0:=by unfold H;rw [zeros];apply Finset.sum_eq_zero;intro t _; exact mul_zero _

def two714 (i j:Fin r) : Matrix (Fin 1⊕Fin 1) (Fin a×Fin b) ℂ :=
  Matrix.of (Sum.elim (fun _ t=>paperRawX1716 u j t.1*paperRawY1716 u i t.2)
    (fun _ t=>paperRawX1716 u i t.1*paperRawY1716 u j t.2))

theorem shared714 (F:PaperRawFVars1716 a b r→ℂ) (i j:Fin r) :
    (two714 u i j * paperLiteralSupport1550 F).rank=finrank ℂ (pair711 u F i j) := by
  rw [Matrix.rank_eq_finrank_span_row]
  unfold pair711
  apply congrArg (fun z : (Fin 1⊕Fin 1)→Fin r→ℂ => finrank ℂ (span ℂ (Set.range z)))
  funext x h
  rcases x with x|x <;> rfl

theorem loss714 {e n:ℕ} (i j:Fin r) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin e) ℂ) (M:Matrix (Fin e) (Fin r) ℂ) (Z:Matrix (Fin e) (Fin n) ℂ)
    (inc:range M.mulVecLin≤range Z.mulVecLin) (lift:N*M=paperLiteralSupport1550 F)
    (joint:2≤finrank ℂ (pair711 u F i j)) :
    let A (t:Fin r):=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) t
    let C (t:Fin r):=ker (A t * (N*Z)).mulVecLin
    finrank ℂ (C i⊔C j : Submodule ℂ (Fin n→ℂ))+2≤n := by
  classical
  intro A C
  let B:=two714 u i j
  have sz:2≤(B*(N*Z)).rank:=by
    rw [←Matrix.mul_assoc]
    refine le_trans ?_ (lower713 (B*N) M Z inc)
    rw [Matrix.mul_assoc,lift]
    exact (shared714 u F i j).symm ▸ joint
  have low : C i⊔C j≤ker (B*(N*Z)).mulVecLin:=by
    apply sup_le
    · intro v hv
      change (A i*(N*Z))*ᵥv=0 at hv
      change (B*(N*Z))*ᵥv=0
      rw [← Matrix.mulVec_mulVec] at hv ⊢
      have h:=ann714 u i j _ hv
      funext x
      rcases x with x|x
      · exact h.2
      exact h.1
    intro v hv
    change (A j*(N*Z))*ᵥv=0 at hv
    change (B*(N*Z))*ᵥv=0
    rw [← Matrix.mulVec_mulVec] at hv ⊢
    have h:=ann714 u j i _ hv
    funext x
    rcases x with x|x
    · exact h.1
    exact h.2
  have rk:=(B*(N*Z)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at rk
  unfold Matrix.rank at sz
  have :=Submodule.finrank_mono low
  omega
#print axioms loss714
end
end RectangularH3.PaperPencil
