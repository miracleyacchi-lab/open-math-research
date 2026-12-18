import SplitProjectedGate160
import SplitThirdSeat159

namespace RectangularH3.SmallWide.Split160
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
noncomputable section
variable {r c d : ℕ}

/-- The arbitrary individual third-seat assignment specializes the fixed
fraction-free polynomial quotient itself, not just some quotient. -/
theorem specialize_fixed_seats {J : Type*}
    (E : Fin d ⊕ Fin (c-d) ≃ Fin c)
    (head : Fin d ↪ Fin r) (outside : J ↪ Fin r)
    (hdisj : ∀ i j, head i ≠ outside j) (slot : J → Fin (c-d)) :
    ∃ p : RawVar r c → ℂ,
      (pivotBlock E ((markRows (b:=c) head).map (eval p))).det = 1 ∧
      ∀ t, vecMul (fun j => p (outside t,j))
        ((polyHead E (markRows head)).map (eval p)) = axis (slot t) := by
  classical
  let z : Fin r → Fin c → ℂ := fun j =>
    if h : ∃ i, head i=j then axis (E (.inl (Classical.choose h)))
    else if h' : ∃ i, outside i=j then axis (E (.inr (slot (Classical.choose h')))) else 0
  let p : RawVar r c → ℂ := fun ij => z ij.1 ij.2
  let U : Matrix (Fin d) (Fin c) ℂ := fun i j => z (head i) j
  have hp : (markRows (b:=c) head).map (eval p) = U := by
    ext i j
    simp [markRows, rawPoly,p,U]
  have hhead (i : Fin d) : U i=axis (E (.inl i)) := by
    have h : ∃ t,head t=head i := ⟨i,rfl⟩
    have he : Classical.choose h=i := head.injective (Classical.choose_spec h)
    change z (head i)=_
    simp only [z,dif_pos h,he]
  have hext (j : J) : z (outside j)=axis (E (.inr (slot j))) := by
    have hn : ¬∃ i,head i=outside j := fun ⟨i,hi⟩ => hdisj i j hi
    have h : ∃ t,outside t=outside j := ⟨j,rfl⟩
    have he : Classical.choose h=j := outside.injective (Classical.choose_spec h)
    simp only [z,dif_neg hn,dif_pos h,he]
  have hA : pivotBlock E U = 1 := by
    ext i j
    change U i (E (.inl j)) = _
    simp [hhead, axis, Matrix.one_apply]
  refine ⟨p, by rw [hp,hA,Matrix.det_one],?_⟩
  intro t
  rw [eval_polyHead,hp]
  change vecMul (z (outside t)) (literalHeadQuotient E U) = _
  rw [hext]
  funext j
  have hx : vecMul (axis (E (.inr (slot t)))) (literalHeadQuotient E U) j =
      literalHeadQuotient E U (E (.inr (slot t))) j := by
    simp [Matrix.vecMul,dotProduct,axis,ite_mul]
  rw [hx]
  change clearedHead (pivotBlock E U) (restBlock E U) (E.symm (E (.inr (slot t)))) j = _
  rw [E.symm_apply_apply,hA]
  change (1 : Matrix (Fin d) (Fin d) ℂ).det *
      (1 : Matrix (Fin (c-d)) (Fin (c-d)) ℂ) (slot t) j = _
  rw [Matrix.det_one,one_mul]
  simp [Matrix.one_apply,axis,eq_comm]

#print axioms specialize_fixed_seats
end
end RectangularH3.SmallWide.Split160
