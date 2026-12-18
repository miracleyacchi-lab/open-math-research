import LiteralQuotient154
import PacketReceiver

namespace RectangularH3.SmallWide.Split161
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split154
noncomputable section
variable {b s t : ℕ}

def coordHead (E : Fin s ⊕ Fin (b-s) ≃ Fin b) : Matrix (Fin s) (Fin b) ℂ :=
  fun i j => axis (E (.inl i)) j

theorem coordHead_pivot (E : Fin s ⊕ Fin (b-s) ≃ Fin b) :
    pivotBlock E (coordHead E)=1 := by
  ext i j
  simp [pivotBlock,coordHead,axis,Matrix.one_apply]

/-- On coordinate head rows the literal adjugate-cleared projection
is exactly coordinate restriction, including orientation and scale. -/
theorem coordHead_read (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (x : Fin b → ℂ) :
    vecMul x (literalHeadQuotient E (coordHead E)) = x ∘ outPart E := by
  have hB : restBlock E (coordHead E)=0 := by
    ext i j
    simp [restBlock,coordHead,axis]
  funext j
  change (∑ i, x i * literalHeadQuotient E (coordHead E) i j)=x (outPart E j)
  rw [← E.sum_comp,Fintype.sum_sum_type]
  have h0 (i : Fin s) : literalHeadQuotient E (coordHead E) (E (.inl i)) j=0 := by
    change clearedHead (pivotBlock E (coordHead E)) (restBlock E (coordHead E))
      (E.symm (E (.inl i))) j=0
    rw [E.symm_apply_apply,hB]
    change (-((pivotBlock E (coordHead E)).adjugate*(0:Matrix (Fin s) (Fin (b-s)) ℂ))) i j=0
    simp
  have h1 (i : Fin (b-s)) :
      literalHeadQuotient E (coordHead E) (E (.inr i)) j=(1:Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j := by
    change clearedHead (pivotBlock E (coordHead E)) (restBlock E (coordHead E))
      (E.symm (E (.inr i))) j=_
    rw [E.symm_apply_apply,coordHead_pivot]
    change (1:Matrix (Fin s) (Fin s) ℂ).det * (1:Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j=_
    rw [Matrix.det_one,one_mul]
  simp [h0,h1,Matrix.one_apply,mul_ite]
  rfl

theorem two_coordinate_quotients_onto (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (disj : ∀ i j, outPart E i ≠ outPart D j) :
    Function.Surjective (fun x : Fin b → ℂ => (vecMul x (literalHeadQuotient E (coordHead E)),
        vecMul x (literalHeadQuotient D (coordHead D)))) := by
  classical
  intro u
  let x : Fin b → ℂ := fun k =>
    if he : ∃ i, outPart E i=k then u.1 (Classical.choose he)
    else if hd : ∃ j, outPart D j=k then u.2 (Classical.choose hd) else 0
  refine ⟨x,?_⟩
  change (vecMul x (literalHeadQuotient E (coordHead E)), vecMul x (literalHeadQuotient D (coordHead D))) = u
  rw [coordHead_read,coordHead_read]
  apply Prod.ext
  · funext i
    have hi : ∃ j, outPart E j=outPart E i := ⟨i,rfl⟩
    have he : Classical.choose hi=i := (outPart E).injective (Classical.choose_spec hi)
    simp only [Function.comp_apply,x,dif_pos hi,he]
  · funext j
    have h0 : ¬∃ i, outPart E i=outPart D j := fun ⟨i,hi⟩ => disj i j hi
    have hi : ∃ i, outPart D i=outPart D j := ⟨j,rfl⟩
    have he : Classical.choose hi=j := (outPart D).injective (Classical.choose_spec hi)
    simp only [Function.comp_apply,x,dif_neg h0,dif_pos hi,he]

#print axioms coordHead_read
#print axioms two_coordinate_quotients_onto
end
end RectangularH3.SmallWide.Split161
