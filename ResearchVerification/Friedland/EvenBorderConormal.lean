import ResearchVerification.Friedland.BorderNormalForm
import ResearchVerification.Friedland.ReservedBorder

/-! Even first-axis universal border conormal elimination, using actual
paired first factors and shared long tails. The cardinal equivalences
encode a = 2s and reserve = s-1, with no limit on the number of free
old coordinates. -/

namespace ResearchVerification.Friedland.EvenBorderConormal

open scoped BigOperators
open BorderNormalForm

variable {K : Type*} [Field K]

theorem paired_zero (t s x y : K) (h : t≠s)
    (h0 : x+y=0) (h1 : t*x+s*y=0) : x=0 ∧ y=0 := by
  have hmul : (t-s)*x=0 := by linear_combination h1-s*h0
  have hx : x=0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hx,by simpa [hx] using h0⟩

variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D]

abbrev Slice (G : Type) := G × Fin 2
abbrev Old (C D : Type) := C ⊕ D

/-- All equations below are literal evaluations at extra points or at
the old points with first factor e_(g,0)+e_(g,1) and both long factors
equal to the free-coordinate unit d. -/
theorem even_conormal
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    ∃ t : Slice G → ℂ, ∃ Y Z : Slice G → Old C D → ℂ,
      ∀ F : Slice G → Axis (Old C D) → Axis (Old C D) → ℂ,
      (∀ i j k, F i (.inr j) (.inr k)=0) →
      (∀ i j, leftArm (F i) (point (t i) (Z i)) j=0) →
      (∀ i k, rightArm (F i) (point (t i) (Y i)) k=0) →
      (∀ i j, eval (F i) (point (t j) (Y j)) (point (t j) (Z j))=0) →
      (∀ g d h, F (g,0) (.inl h) (.inr (.inr d))+
        F (g,1) (.inl h) (.inr (.inr d))=0) →
      (∀ g d h, F (g,0) (.inr (.inr d)) (.inl h)+
        F (g,1) (.inr (.inr d)) (.inl h)=0) →
      F=0 := by
  classical
  let t : Slice G → ℂ := fun i => ((Fintype.equivFin (Slice G) i).val : ℂ)
  have ht : Function.Injective t := by
    intro i j hij
    apply (Fintype.equivFin (Slice G)).injective
    apply Fin.ext
    change ((Fintype.equivFin (Slice G) i).val : ℂ) =
      ((Fintype.equivFin (Slice G) j).val : ℂ) at hij
    exact_mod_cast hij
  obtain ⟨z,hz⟩ := ReservedBorder.all_reserved_kernels_zero t t ht ht e
  let Y : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inr b)) (fun _ => 0)
  let Z : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inl b)) (fun _ => 0)
  refine ⟨t,Y,Z,?_⟩
  intro F hOld hL hR hRad hP hQ
  choose p q c hform using fun i =>
    normal_form (F i) (t i) (t i) (Y i) (Z i) (hOld i) (hL i) (hR i)
  have hpFree (i : Slice G) (d : D) : p i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hP g d 1
    have h1 := hP g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * p (g,0) (.inr d)+t (g,1)*p (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hqFree (i : Slice G) (d : D) : q i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hQ g d 1
    have h1 := hQ g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * q (g,0) (.inr d)+t (g,1)*q (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hreserved (i : Slice G) :
      ∀ f : ReservedBorder.Coeff C → ℂ,
        f none=c i →
        (∀ b, f (some (.inl b))=p i (.inl b)) →
        (∀ b, f (some (.inr b))=q i (.inl b)) → f=0 := by
    intro f hf hp hq
    apply hz i f
    funext j
    let δ : ℂ := t j-t i
    have hd : δ≠0 := sub_ne_zero.mpr (fun hh => j.property (ht hh))
    let P : ℂ := ∑ b : C, p i (.inl b)*(z (j.val,.inl b)-z (i,.inl b))
    let Q : ℂ := ∑ b : C, q i (.inl b)*(z (j.val,.inr b)-z (i,.inr b))
    have hval := hRad i j.val
    rw [evaluate_normal (F i) (t i) (t i) (Y i) (Z i)
      (p i) (q i) (c i) (hform i)] at hval
    have hPsum : (∑ b : Old C D, p i b*(Z j b-Z i b))=P := by
      simp [Z,P,Fintype.sum_sum_type]
    have hQsum : (∑ b : Old C D, q i b*(Y j b-Y i b))=Q := by
      simp [Y,Q,Fintype.sum_sum_type]
    rw [hPsum,hQsum] at hval
    change δ*P+δ*Q+c i*δ*δ=0 at hval
    have hmul : δ*(P+Q+c i*δ)=0 := by linear_combination hval
    have hlin := (mul_eq_zero.mp hmul).resolve_left hd
    have hpSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))=δ⁻¹*P := by
      unfold P
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hqSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b))=δ⁻¹*Q := by
      unfold Q
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    change (((ReservedBorder.localMatrix t t i).map (MvPolynomial.eval z)).mulVec f) j=0
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_option,
      ReservedBorder.localMatrix,map_one,one_mul,hf,Fintype.sum_sum_type,
      map_mul,MvPolynomial.eval_C,map_sub,MvPolynomial.eval_X,hp,hq]
    change c i+((∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))+
      (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b)))=0
    rw [hpSum,hqSum]
    calc
      _ = δ⁻¹*(P+Q+c i*δ) := by field_simp [hd] <;> ring
      _ = 0 := by rw [hlin,mul_zero]
  have hall (i : Slice G) : p i=0 ∧ q i=0 ∧ c i=0 := by
    let f : ReservedBorder.Coeff C → ℂ := fun x =>
      match x with
      | none => c i
      | some (.inl b) => p i (.inl b)
      | some (.inr b) => q i (.inl b)
    have h := hreserved i f rfl (fun _ => rfl) (fun _ => rfl)
    refine ⟨?_,?_,?_⟩
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inl b))
      · exact hpFree i d
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inr b))
      · exact hqFree i d
    · exact congrFun h none
  funext i j k
  obtain ⟨hp,hq,hc⟩ := hall i
  rw [hform,hp,hq,hc]
  cases j <;> cases k <;> simp [tail]

#print axioms paired_zero
#print axioms even_conormal

end ResearchVerification.Friedland.EvenBorderConormal
