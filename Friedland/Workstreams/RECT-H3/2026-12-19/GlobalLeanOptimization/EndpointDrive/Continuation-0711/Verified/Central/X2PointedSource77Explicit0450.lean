import X2PhysicalSourceOnly2033
import X2JointFrameAvoidance0245
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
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
theorem x2_pointed_source_77_explicit0450 (q : D↪A) (p : (A⊕D)↪B)
    (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) :
    ∃ t : Slot→ℂ,
      let S := cotypeOwnerSource1444 t star e
      let W := (Submodule.span ℂ (Set.range (cotypeBasicLift1444
        (T:=T) (fun b a=>t (.w b a))).col))
      let WP := (Submodule.span ℂ (Set.range ((cotypeBasicLift1444
        (T:=T) (fun b a=>t (.w b a))) * (Matrix.of (fun a d=>t (.wp a d)) : Matrix A D ℂ)).col))
      let O := Submodule.span ℂ (Set.range fun j : D⊕U => S.col (e.symm (.inr (.inl j))))
      let D0 := markedPhysicalDiagonal1352 (fun l=>t (.slope l)) 0
      let Ds := markedPhysicalDiagonal1352 (fun l=>t (.slope l)) (t (.slope (.inr star)))
      t .anchor=0 ∧ S.det≠0 ∧ (∀ b,t (.slope (.inl b))≠0) ∧ (∀ b,t (.slope (.inl b))≠t (.slope (.inr star))) ∧ Function.Injective D0 ∧ Function.Injective Ds ∧
      Disjoint O (W.map D0) ∧ O ⊓ W.map Ds = WP.map Ds := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  let s : F→ℂ := Sum.elim (fun b=>if ∃ j : D, b=p (.inr j) then 2 else 1) (fun _=>3)
  let WB : Matrix B A ℂ := fun b i=>
    if b=p (.inl i) then 1 else if ∃ j : D,b=p (.inr j) ∧ q j=i then 1 else 0
  let WP : Matrix A D ℂ := fun i j=>if i=q j then 1 else 0
  let WC : Matrix A H ℂ := 0
  let L : Matrix F A ℂ := cotypeBasicLift1444 WB
  let P := markedPhysicalDiagonal1352 s (s (.inr star))
  have hs : ∀ i : B,s (.inl i)≠s (.inr star) := by
    intro i
    change (if ∃j:D,i=p (.inr j) then (2:ℂ) else 1)≠3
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
  have hPH (v : F→ℂ) (i : A) : P v (.inl (p (.inl i)))=(-1/2:ℂ)*v (.inl (p (.inl i))) := by
    change (s (.inl (p (.inl i)))-s (.inr star))⁻¹*v (.inl (p (.inl i)))=_
    rw [hsH]
    change ((1:ℂ)-3)⁻¹*_ = _
    norm_num
  have hPT (v : F→ℂ) (j : D) : P v (.inl (p (.inr j)))=(-1:ℂ)*v (.inl (p (.inr j))) := by
    change (s (.inl (p (.inr j)))-s (.inr star))⁻¹*v (.inl (p (.inr j)))=_
    rw [hsT]
    change ((2:ℂ)-3)⁻¹*_ = _
    norm_num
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
  let P0 := markedPhysicalDiagonal1352 s 0
  have hs0 : ∀ i : B,s (.inl i)≠0 := by
    intro i
    change (if ∃j:D,i=p (.inr j) then (2:ℂ) else 1)≠0
    split <;> norm_num
  have hP0 := (marked_physical_diagonal_read1352 s 0 hs0).1
  have hP0H (v : F→ℂ) (i : A) : P0 v (.inl (p (.inl i)))=v (.inl (p (.inl i))) := by
    change (s (.inl (p (.inl i)))-0)⁻¹*v (.inl (p (.inl i)))=_
    rw [hsH]; simp
  have hP0T (v : F→ℂ) (j : D) : P0 v (.inl (p (.inr j)))=(2:ℂ)⁻¹*v (.inl (p (.inr j))) := by
    change (s (.inl (p (.inr j)))-0)⁻¹*v (.inl (p (.inr j)))=_
    rw [hsT,sub_zero]
  let W := Submodule.span ℂ (Set.range L.col)
  let Wp := Submodule.span ℂ (Set.range (L*WP).col)
  let S := Wp.map P
  have hWp : Wp≤W := by
    change Submodule.span ℂ (Set.range (L*WP).col) ≤ Submodule.span ℂ (Set.range L.col)
    rw [←Matrix.range_mulVecLin,←Matrix.range_mulVecLin]
    rintro _ ⟨x,rfl⟩
    exact ⟨WP.mulVec x, by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,←Matrix.mulVec_mulVec]⟩
  have hW : finrank ℂ W=Fintype.card A := finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hI)
  have hWpD : finrank ℂ Wp=Fintype.card D := finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hJ)
  have hSD : finrank ℂ S=Fintype.card D := (Submodule.equivMapOfInjective P hP Wp).finrank_eq.symm.trans hWpD
  have hDS0 : Disjoint S (W.map P0) := by
    change Disjoint ((Submodule.span ℂ (Set.range (L*WP).col)).map P)
      ((Submodule.span ℂ (Set.range L.col)).map P0)
    rw [←Matrix.range_mulVecLin,←Matrix.range_mulVecLin,←LinearMap.range_comp,←LinearMap.range_comp]
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,hw⟩ := hx'
    change P0 (L.mulVec w)=P ((L*WP).mulVec v) at hw
    rw [←Matrix.mulVec_mulVec] at hw
    have hv : v=0 := by
      funext j
      have hh := congrFun hw (.inl (p (.inl (q j))))
      have ht := congrFun hw (.inl (p (.inr j)))
      rw [hP0H,hHead,hPH,hHead,hWPh] at hh
      rw [hP0T,hTail,hPT,hTail,hWPh] at ht
      change v j=0
      linear_combination (4/3:ℂ)*ht-(2/3:ℂ)*hh
    subst v; simp
  let Tests : Fin 3→Submodule ℂ (F→ℂ) := ![W,W.map P0,W.map P]
  have hBudget (i : Fin 3) : finrank ℂ (S⊔Tests i : Submodule ℂ (F→ℂ))+Fintype.card U≤finrank ℂ (F→ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_congr e]
    simp only [Fintype.card_sum]
    have hTests : finrank ℂ (Tests i)=Fintype.card A := by
      fin_cases i
      · exact hW
      · exact (Submodule.equivMapOfInjective P0 hP0 W).finrank_eq.symm.trans hW
      · exact (Submodule.equivMapOfInjective P hP W).finrank_eq.symm.trans hW
    have hRank := Submodule.finrank_sup_add_finrank_inf_eq S (Tests i)
    rw [hSD,hTests] at hRank
    omega
  obtain ⟨O,hSO,hO,hOI⟩ := extend_prescribed_intersections_0245 S Tests (Fintype.card U) hBudget
  have hOW : Disjoint W O := by
    have hh : O⊓W=S⊓W := hOI 0
    exact Disjoint.symm (disjoint_iff.mpr (hh.trans hDis.eq_bot))
  have hO0 : Disjoint O (W.map P0) := by
    have hh : O⊓W.map P0=S⊓W.map P0 := hOI 1
    exact disjoint_iff.mpr (hh.trans hDS0.eq_bot)
  have hOS : O⊓W.map P=S := by
    have hh : O⊓W.map P=S⊓W.map P := hOI 2
    rw [hh,inf_eq_left.mpr (Submodule.map_mono hWp)]
  have hMarked (i : D) : P ((L*WP).col i) ∈ O :=
    hSO ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨t,ht,_,hTout,hSlope,_,_,hWB,hWP,_,hAnchor⟩ :=
    x2_cotype_fixed_source_slots1702 (VN:=VN) (VO:=VO) (VV:=VV) (J:=J)
      s (fun _=>0) (fun _=>0) 0 star WB WP WC W O hs
      (fun i=>Submodule.subset_span ⟨i,rfl⟩) hMarked
      (Matrix.mulVec_injective_iff.mp hI) (Matrix.mulVec_injective_iff.mp hJ)
      hOW e (by rw [hO,hSD])
  let S₀ := cotypeOwnerSource1444 t star e
  let O₀ := Submodule.span ℂ (Set.range fun j : D⊕U => S₀.col (e.symm (.inr (.inl j))))
  have hOeq : O₀=O := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hTout j)
    · have hLin : LinearIndependent ℂ S₀.col :=
        Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S₀).mpr (isUnit_iff_ne_zero.mpr ht)))
      have hsub := hLin.comp (fun j : D⊕U=>e.symm (.inr (.inl j)))
        (e.symm.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
      rw [hO,hSD]
      change Fintype.card D + Fintype.card U ≤ finrank ℂ (Submodule.span ℂ (Set.range (S₀.col ∘ fun j : D⊕U=>e.symm (.inr (.inl j)))))
      rw [finrank_span_eq_card hsub,Fintype.card_sum]
  have hL : (cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a)))=L := by
    ext i j; cases i <;> simp [cotypeBasicLift1444,L,hWB]
  have hWp' : (Matrix.of (fun a d=>t (.wp a d)) : Matrix A D ℂ) = WP := by ext a d; exact hWP a d
  refine ⟨t,?_⟩
  change t .anchor=0 ∧ S₀.det≠0 ∧ (∀ b,t (.slope (.inl b))≠0) ∧ (∀ b,t (.slope (.inl b))≠t (.slope (.inr star))) ∧ Function.Injective (markedPhysicalDiagonal1352 (fun l=>t (.slope l)) 0) ∧ Function.Injective (markedPhysicalDiagonal1352 (fun l=>t (.slope l)) (t (.slope (.inr star)))) ∧ Disjoint O₀ ((Submodule.span ℂ (Set.range (cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a))).col)).map (markedPhysicalDiagonal1352 (fun l=>t (.slope l)) 0)) ∧ O₀ ⊓ ((Submodule.span ℂ (Set.range (cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a))).col)).map (markedPhysicalDiagonal1352 (fun l=>t (.slope l)) (t (.slope (.inr star))))) = (Submodule.span ℂ (Set.range ((cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a))) * (Matrix.of (fun a d=>t (.wp a d)) : Matrix A D ℂ)).col)).map (markedPhysicalDiagonal1352 (fun l=>t (.slope l)) (t (.slope (.inr star))))
  refine ⟨hAnchor,ht,?_,?_,?_⟩
  · simpa only [hSlope] using hs0
  · simpa only [hSlope] using hs
  · rw [show (fun l=>t (.slope l))=s from funext hSlope,hSlope (.inr star),hL,hWp',hOeq]
    exact ⟨hP0,hP,hO0,hOS⟩
#print axioms x2_pointed_source_77_explicit0450
end RectangularH3.X2
