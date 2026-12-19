import CoreFanHigherPinnedParameters571
import ContactOpen

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section

def anchoredCompletion584 {I A : Type*} {K : Type*} [Zero K] [One K]
    (s : I ↪ A) (v : I → A → K) : Matrix A A K := by
  classical
  exact Matrix.of fun a j => if h : j∈Set.range s then
    v ((Equiv.ofInjective s s.injective).symm ⟨j,h⟩) a else if a=j then 1 else 0

theorem anchoredCompletion_col584 {I A : Type*} {K : Type*} [Zero K] [One K]
    (s : I ↪ A) (v : I → A → K) (i : I) : (anchoredCompletion584 s v).col (s i)=v i := by
  classical
  funext a
  have hi : s i ∈ Set.range s := ⟨i,rfl⟩
  have h : (Equiv.ofInjective s s.injective).symm ⟨s i,hi⟩=i :=
    (Equiv.ofInjective s s.injective).symm_apply_apply i
  simp [anchoredCompletion584,Matrix.col,h]

theorem anchoredCompletion_id584 {I A : Type*} [DecidableEq A] {K : Type*} [Zero K] [One K]
    (s : I ↪ A) : anchoredCompletion584 s (fun i a => if a=s i then (1:K) else 0)=1 := by
  classical
  apply Matrix.ext
  intro a j
  by_cases hj : j∈Set.range s
  · obtain ⟨i,rfl⟩ := hj
    exact (congrFun (anchoredCompletion_col584 s (fun i a => if a=s i then (1:K) else 0) i) a).trans
      (by simp [Matrix.one_apply])
  · by_cases ha : a=j
    · simp only [anchoredCompletion584,Matrix.of_apply,dif_neg hj,Matrix.one_apply,if_pos ha]
    · simp only [anchoredCompletion584,Matrix.of_apply,dif_neg hj,Matrix.one_apply,if_neg ha]

theorem anchoredCompletion_map584 {I A : Type*} {σ : Type*}
    (s : I ↪ A) (v : I → A → MvPolynomial σ ℂ) (x : σ → ℂ) :
    (anchoredCompletion584 s v).map (eval x)=
      anchoredCompletion584 s (fun i a => eval x (v i a)) := by
  classical
  apply Matrix.ext
  intro a j
  simp only [Matrix.map_apply,anchoredCompletion584,Matrix.of_apply]
  split_ifs <;> simp

def pinnedFrameAction584 {p s k d r E : ℕ}
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) :
    HigherPinnedAmbient571 p s k d r E → ℂ
  | .inl (.inl (i,j)) => (A *ᵥ fun l => z (.inl (.inl (i,l)))) j
  | .inl (.inr (i,j)) => (B *ᵥ fun l => z (.inl (.inr (i,l)))) j
  | .inr v => z (.inr v)

def pinnedFramePoly584 {p s k d r E : ℕ}
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (v : HigherPinnedAmbient571 p s k d r E) : MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ :=
  match v with
  | .inl (.inl (i,j)) => ∑ l, C (A j l) * X (.inl (.inl (i,l)))
  | .inl (.inr (i,j)) => ∑ l, C (B j l) * X (.inl (.inr (i,l)))
  | .inr v => X (.inr v)

theorem pinnedFramePoly_eval584 {p s k d r E : ℕ}
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (v : HigherPinnedAmbient571 p s k d r E) :
    eval z (pinnedFramePoly584 A B v)=pinnedFrameAction584 A B z v := by
  rcases v with ((⟨i,j⟩|⟨i,j⟩)|v) <;>
    simp [pinnedFramePoly584,pinnedFrameAction584,Matrix.mulVec,dotProduct]

/-- Restrict a genuine open to one translated pinned slice. No invariance
of the raw predicate under change of basis is presumed. -/
theorem generic_on_fixed_frame584 {p s k d r E : ℕ}
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    {P : (HigherPinnedAmbient571 p s k d r E → ℂ) → Prop}
    (hP : Generic P) :
    ∃ (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
      (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ),
      IsUnit A.det ∧ IsUnit B.det ∧
      Generic (fun z => P (pinnedFrameAction584 A B (higherPin571 mark sel z))) := by
  classical
  let α : Fin k ↪ HigherFirst432 p s := ⟨fun i => .inl (mark i),Sum.inl_injective.comp mark.injective⟩
  let β : Fin k ↪ HigherSecond432 k d := ⟨Sum.inl,Sum.inl_injective⟩
  let A₀ := anchoredCompletion584 α (fun i j => X (.inl (.inl (sel i,j))) :
    Fin k → HigherFirst432 p s → MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ)
  let B₀ := anchoredCompletion584 β (fun i j => X (.inl (.inr (sel i,j))) :
    Fin k → HigherSecond432 k d → MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ)
  let z₀ := higherPin571 mark sel (0 : HigherPinnedAmbient571 p s k d r E → ℂ)
  have hz₀ := higher_pin_selected571 mark sel (0 : HigherPinnedAmbient571 p s k d r E → ℂ)
  have hA₀ : A₀.map (eval z₀)=1 := by
    rw [anchoredCompletion_map584]
    simp only [eval_X]
    have hz : (fun i j => z₀ (.inl (.inl (sel i,j)))) = (fun i j => if j=α i then (1:ℂ) else 0) := by
      funext i j; exact hz₀.1 i j
    rw [hz]
    exact anchoredCompletion_id584 (K:=ℂ) α
  have hB₀ : B₀.map (eval z₀)=1 := by
    rw [anchoredCompletion_map584]
    simp only [eval_X]
    have hz : (fun i j => z₀ (.inl (.inr (sel i,j)))) = (fun i j => if j=β i then (1:ℂ) else 0) := by
      funext i j; exact hz₀.2 i j
    rw [hz]
    exact anchoredCompletion_id584 (K:=ℂ) β
  obtain ⟨f,hf,hUse⟩ := hP
  have hAdet : A₀.det≠0 := by
    intro h
    have h' := congrArg (eval z₀) h
    simp [RingHom.map_det,RingHom.mapMatrix_apply,hA₀] at h'
  have hBdet : B₀.det≠0 := by
    intro h
    have h' := congrArg (eval z₀) h
    simp [RingHom.map_det,RingHom.mapMatrix_apply,hB₀] at h'
  have hOp : Generic (fun z => eval z f≠0 ∧
      (A₀.map (eval z)).det≠0 ∧ (B₀.map (eval z)).det≠0) := by
    refine ⟨f*(A₀.det*B₀.det),mul_ne_zero hf (mul_ne_zero hAdet hBdet),fun z hz => ?_⟩
    rw [map_mul,map_mul,RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply] at hz
    exact ⟨left_ne_zero_of_mul hz,left_ne_zero_of_mul (right_ne_zero_of_mul hz),
      right_ne_zero_of_mul (right_ne_zero_of_mul hz)⟩
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨u,hu,hA,hB⟩ := hOp.nonempty
  let A := A₀.map (eval u)
  let B := B₀.map (eval u)
  let z := pinnedFrameAction584 A⁻¹ B⁻¹ u
  have hPin : HigherPinned571 mark sel z := by
    have hCa (i) : A.col (α i)=fun j => u (.inl (.inl (sel i,j))) := by
      rw [show A=A₀.map (eval u) from rfl,anchoredCompletion_map584,anchoredCompletion_col584]
      simp
    have hCb (i) : B.col (β i)=fun j => u (.inl (.inr (sel i,j))) := by
      rw [show B=B₀.map (eval u) from rfl,anchoredCompletion_map584,anchoredCompletion_col584]
      simp
    refine ⟨fun i j => ?_,fun i j => ?_⟩
    · change (A⁻¹ *ᵥ (fun l => u (.inl (.inl (sel i,l))))) j=_
      rw [← hCa,← Matrix.mulVec_single_one A,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
      simp [Pi.single_apply,α]
    · change (B⁻¹ *ᵥ (fun l => u (.inl (.inr (sel i,l))))) j=_
      rw [← hCb,← Matrix.mulVec_single_one B,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mulVec]
      simp [Pi.single_apply,β]
  have hBack : pinnedFrameAction584 A B z=u := by
    funext v
    rcases v with ((⟨i,j⟩|⟨i,j⟩)|v)
    · change (A *ᵥ (A⁻¹ *ᵥ fun l => u (.inl (.inl (i,l))))) j=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
    · change (B *ᵥ (B⁻¹ *ᵥ fun l => u (.inl (.inr (i,l))))) j=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mulVec]
    · rfl
  let g := higherPinPoly571 mark sel (bind₁ (pinnedFramePoly584 A B) f)
  have hg (v : HigherPinnedAmbient571 p s k d r E → ℂ) :
      eval v g=eval (pinnedFrameAction584 A B (higherPin571 mark sel v)) f := by
    rw [show g=_ from rfl,higher_pin_poly_eval571]
    change aeval _ (bind₁ _ f)=_
    rw [aeval_bind₁]
    change aeval (fun i => aeval (higherPin571 mark sel v) (pinnedFramePoly584 A B i)) f =
      aeval (pinnedFrameAction584 A B (higherPin571 mark sel v)) f
    congr 2
    funext i
    exact pinnedFramePoly_eval584 A B _ i
  have hg0 : eval z g≠0 := by rw [hg,higher_pin_eq_self571 mark sel z hPin,hBack]; exact hu
  refine ⟨A,B,isUnit_iff_ne_zero.mpr hA,isUnit_iff_ne_zero.mpr hB, g,fun h => hg0 (by rw [h,map_zero]),?_⟩
  intro v hv
  apply hUse
  rwa [← hg]

#print axioms generic_on_fixed_frame584
end
end RectangularH3.FortyEight.SmallWide
