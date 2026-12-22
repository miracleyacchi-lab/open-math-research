import X2PhysicalSourceOnly2033
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
namespace RectangularH3.X2
open Matrix Module LinearMap Submodule
open scoped BigOperators
variable {B T J A D U E H VN VO VV : Type}
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D] [Fintype U] [Fintype E]
local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H VN VO VV

/-- Explicit paired basic-coordinate source. Each marked direction lies
in the graph of a literal pair of coordinates; the physical reciprocal
diagonal separates that graph from its shifted marked span. The dimension
assumptions are precisely the existence of these disjoint slots. -/
theorem x2_pointed_source_explicit0338 (q : D↪A) (p : (A⊕D)↪B)
    (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) :
    ∃ t : Slot→ℂ, (cotypeOwnerSource1444 t star e).det≠0 := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  let s : F→ℂ := Sum.elim (fun b=>if ∃ j : D, b=p (.inr j) then 2 else 1) (fun _=>0)
  let WB : Matrix B A ℂ := fun b i=>
    if b=p (.inl i) then 1 else if ∃ j : D,b=p (.inr j) ∧ q j=i then 1 else 0
  let WP : Matrix A D ℂ := fun i j=>if i=q j then 1 else 0
  let WC : Matrix A H ℂ := 0
  let L : Matrix F A ℂ := cotypeBasicLift1444 WB
  let P := markedPhysicalDiagonal1352 s (s (.inr star))
  have hs : ∀ i : B,s (.inl i)≠s (.inr star) := by
    intro i
    change (if ∃j:D,i=p (.inr j) then (2:ℂ) else 1)≠0
    split <;> norm_num
  have hP := (marked_physical_diagonal_read1352 s (s (.inr star)) hs).1
  have hLh (i k : A) : L (.inl (p (.inl i))) k = if i=k then 1 else 0 := by
    have hneg : ¬∃ j:D,p (.inl i)=p (.inr j) ∧ q j=k := by
      rintro ⟨j,h,_⟩
      exact Sum.inl_ne_inr (p.injective h)
    change (if p (.inl i)=p (.inl k) then (1:ℂ) else if _ then 1 else 0)=_
    rw [if_neg hneg]
    by_cases he:i=k
    · subst k; simp
    · rw [if_neg he,if_neg (fun h=>he (Sum.inl_injective (p.injective h)))]
  have hLt (j : D) (k : A) : L (.inl (p (.inr j))) k = if q j=k then 1 else 0 := by
    have hneg : p (.inr j)≠p (.inl k) := fun h=>Sum.inr_ne_inl (p.injective h)
    have he : (∃ z:D,p (.inr j)=p (.inr z) ∧ q z=k) ↔ q j=k := by
      constructor
      · rintro ⟨z,h,hk⟩
        rwa [← Sum.inr_injective (p.injective h)] at hk
      · exact fun h=>⟨j,rfl,h⟩
    change (if p (.inr j)=p (.inl k) then (1:ℂ) else if _ then 1 else 0)=_
    rw [if_neg hneg]
    simp only [he]
  have hHead (v : A→ℂ) (i : A) : L.mulVec v (.inl (p (.inl i))) = v i := by
    simp [Matrix.mulVec,dotProduct,hLh]
  have hTail (v : A→ℂ) (j : D) : L.mulVec v (.inl (p (.inr j))) = v (q j) := by
    simp [Matrix.mulVec,dotProduct,hLt]
  have hWPh (v : D→ℂ) (j : D) : WP.mulVec v (q j)=v j := by
    simp [Matrix.mulVec,dotProduct,WP,q.injective.eq_iff]
  have hI : Function.Injective L.mulVec := by
    intro v w h
    funext i
    have hh := congrFun h (.inl (p (.inl i)))
    rwa [hHead,hHead] at hh
  have hJ : Function.Injective (L*WP).mulVec := by
    intro v w h
    have hh : WP.mulVec v=WP.mulVec w := hI (by
      rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at h
      exact h)
    funext j
    have hq := congrFun hh (q j)
    rwa [hWPh,hWPh] at hq
  have hsH (i : A) : s (.inl (p (.inl i)))=1 := by
    have hneg : ¬∃ j:D,p (.inl i)=p (.inr j) := by
      rintro ⟨j,h⟩
      exact Sum.inl_ne_inr (p.injective h)
    exact if_neg hneg
  have hsT (j : D) : s (.inl (p (.inr j)))=2 :=
    if_pos ⟨j,rfl⟩
  have hPH (v : F→ℂ) (i : A) : P v (.inl (p (.inl i)))=v (.inl (p (.inl i))) := by
    change (s (.inl (p (.inl i)))-s (.inr star))⁻¹*v (.inl (p (.inl i)))=_
    rw [hsH]
    change ((1:ℂ)-0)⁻¹*_ = _
    simp
  have hPT (v : F→ℂ) (j : D) : P v (.inl (p (.inr j)))=(2:ℂ)⁻¹*v (.inl (p (.inr j))) := by
    change (s (.inl (p (.inr j)))-s (.inr star))⁻¹*v (.inl (p (.inr j)))=_
    rw [hsT]
    change ((2:ℂ)-0)⁻¹*_ = _
    simp
  have hDis : Disjoint ((Submodule.span ℂ (Set.range (L*WP).col)).map P)
      (Submodule.span ℂ (Set.range L.col)) := by
    rw [← Matrix.range_mulVecLin,← Matrix.range_mulVecLin,← LinearMap.range_comp]
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,hw⟩ := hx'
    change L.mulVec w=P ((L*WP).mulVec v) at hw
    rw [←Matrix.mulVec_mulVec] at hw
    have hv : v=0 := by
      funext j
      have he := congrFun hw (.inl (p (.inl (q j))))
      have ht := congrFun hw (.inl (p (.inr j)))
      rw [hHead,hPH,hHead,hWPh] at he
      rw [hTail,hPT,hTail,hWPh] at ht
      change v j=0
      linear_combination 2*ht-2*he
    subst v
    simp
  obtain ⟨t,ht,_⟩ := x2_physical_source_only2033 (VN:=VN) (VO:=VO) (VV:=VV) (J:=J)
    s 0 0 0 star WB WP WC e hs
    (Matrix.mulVec_injective_iff.mp hI) (Matrix.mulVec_injective_iff.mp hJ) hP hDis
  exact ⟨t,ht⟩

#print axioms x2_pointed_source_explicit0338
end RectangularH3.X2
