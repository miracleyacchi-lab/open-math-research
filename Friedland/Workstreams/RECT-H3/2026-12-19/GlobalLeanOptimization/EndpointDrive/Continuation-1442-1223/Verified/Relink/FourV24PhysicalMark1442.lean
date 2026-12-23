import EvenDivisorPaperPhysical1302
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- One original dependency, with weights supported on the source's
actual labels. The velocity need agree with the monomial only on that
source block, so the opposite plane's velocity can be chosen separately. -/
theorem physical_mark_action1442 {b c r m D:ℕ}
    (J:Fin m↪Fin r) (t:Fin r→ℂ) (ht:Function.Injective (t∘J))
    (x p:Fin r→Fin 4→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (e₁ e₂ e:Fin 4→ℂ) (u:ℕ)
    (hx:∀i h,x (J i) h=e₁ h+t (J i)*e₂ h)
    (hp:∀i h,p (J i) h=t (J i)^u*e h)
    (w:Fin D→Fin m→ℂ) (hw:∀j v,∑i:Fin m,w j i*y (J i) v=0)
    (j:Fin D) (i:Fin m) :
    let W:=Function.extend J (w j) (fun _=>0)
    let d:=evenDivisorDependency1225 t W e₂ y z (J i)
    let A:TensorIndex 4 b c→ℂ:=fun (h,v,k)=>e h*y (J i) v*z (J i) k
    let T:TensorIndex 4 b c→ℂ:=fun (h,v,k)=>e h*
      (∑ a:Fin m,evenDivisorCompletedPower1302 (t∘J) i a u*w j a*y (J a) v)*z (J i) k
    (tangentMatrix x y z).mulVec d=0 ∧
    (tangentMatrix (fun a h=>x a h+p a h) y z-tangentMatrix x y z).mulVec d=
      T-(evenDivisorCompletedPower1302 t (J i) (J i) u*W (J i)) • A := by
  classical
  dsimp only
  let W:=Function.extend J (w j) (fun _=>0)
  let d:=evenDivisorDependency1225 t W e₂ y z (J i)
  have hsupp (a:Fin r) (h:W a≠0) : ∃ k,J k=a := by
    by_contra hh
    exact h (Function.extend_apply' _ _ _ hh)
  have hY (v:Fin b):(∑a:Fin r,W a*y a v)=0 := by
    rw [EvenDivisor.paper_extend_sum1302 J (w j)]
    exact hw j v
  have ht' (a:Fin r) (ha:a≠J i) (hw:W a≠0):t a≠t (J i) := by
    obtain ⟨k,rfl⟩:=hsupp a hw
    intro he
    exact ha (congrArg J (ht he))
  have hx' (a:Fin r) (hw:W a≠0) (h:Fin 4):x a h=e₁ h+t a*e₂ h := by
    obtain ⟨k,rfl⟩:=hsupp a hw
    exact hx k h
  have hM:(tangentMatrix x y z).mulVec d=0 := by
    funext ⟨h,v,k⟩
    simpa only [zero_mul,add_zero,Pi.zero_apply,d] using
      even_divisor_literal_first_coefficient1225 t W e₁ e₂ x p y z (J i) (hx i) hx' ht' hY 0 h v k
  refine ⟨hM,?_⟩
  rw [Matrix.sub_mulVec,hM,sub_zero]
  funext ⟨h,v,k⟩
  have heq:=even_divisor_literal_first_coefficient1225 t W e₁ e₂ x p y z (J i) (hx i) hx' ht' hY 1 h v k
  simp only [one_mul] at heq
  rw [heq]
  have hs : (∑ a,evenDivisorDifferenceWeight1225 t W (J i) a*(p a h-p (J i) h)*y a v)=
      ∑ a,evenDivisorDifferenceWeight1225 t W (J i) a*(t a^u*e h-t (J i)^u*e h)*y a v := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hW:W a=0
    · simp [evenDivisorDifferenceWeight1225,hW]
    · obtain ⟨k,rfl⟩:=hsupp a hW
      rw [hp k h,hp i h]
  rw [hs,even_divisor_power_weight1302 t W (fun a=>y a v) (J i) u (e h) ht']
  have hs' : (∑ a:Fin r,evenDivisorCompletedPower1302 t (J i) a u*W a*y a v)=
      ∑ a:Fin m,evenDivisorCompletedPower1302 (t∘J) i a u*w j a*y (J a) v := by
    calc
      _=∑ a:Fin r,W a*(evenDivisorCompletedPower1302 t (J i) a u*y a v) := by
        apply Finset.sum_congr rfl;intro a _;ring
      _=∑ a:Fin m,w j a*(evenDivisorCompletedPower1302 t (J i) (J a) u*y (J a) v) :=
        EvenDivisor.paper_extend_sum1302 J (w j) _
      _=_ := by
        apply Finset.sum_congr rfl;intro a _
        change _ = evenDivisorCompletedPower1302 t (J i) (J a) u*w j a*y (J a) v
        ring
  rw [hs']
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms physical_mark_action1442
end
end RectangularH3.Four.V24
