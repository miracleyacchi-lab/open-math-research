import X2PhysicalSourceOnly2033
import X2CotypeFixedMarkCoordinates1741
import X2RetainedBasicBasis1818

namespace RectangularH3.X2
open Matrix Module LinearMap Submodule

variable {B T J U E VN VO VV : Type}
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype U] [Fintype E]
local notation "F" => (B ⊕ T)

/-- Recognize actual W′ coefficients in the original basic W basis, then
complete just the source. Nothing outside the original labels is needed
to make this determinant nonzero. -/
theorem x2_physical_source_basis2033
    (W WP : Submodule ℂ (F → ℂ)) (hWP : WP ≤ W)
    (hBasic : ∀ x ∈ W,∀ j : T,x (.inr j)=0)
    (s d : F → ℂ) (z : F → J → ℂ) (anchor : ℂ) (star : T)
    (hs : ∀ i : B,s (.inl i) ≠ s (.inr star))
    (hDs : Function.Injective (markedPhysicalDiagonal1352 s (s (.inr star))))
    (hd : Disjoint (WP.map (markedPhysicalDiagonal1352 s (s (.inr star)))) W) :
    let A := Fin (finrank ℂ W)
    let D := Fin (finrank ℂ WP)
    let C := Fin (finrank ℂ W - finrank ℂ WP)
    ∀ e : F ≃ A ⊕ (D ⊕ U) ⊕ E,
    ∃ t : CotypeOwnerSlot1444 B T J A D U E C VN VO VV → ℂ,
      (cotypeOwnerSource1444 t star e).det ≠ 0 ∧
      (∀ i,t (.slope i) = s i) ∧ (∀ i,t (.speed i)=d i) ∧
      (∀ i j,t (.third i j)=z i j) ∧ t .anchor=anchor := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro A D C e
  obtain ⟨w,hw,hWS⟩ := x2_retained_basic_basis1818 W hBasic
  obtain ⟨wp,hwp,hPS⟩ := x2_retained_basic_basis1818 WP (fun x hx => hBasic x (hWP hx))
  let lift := nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=T)
  have hMap : (Submodule.span ℂ (Set.range w)).map lift = W := by
    rw [Submodule.map_span,← Set.range_comp]
    exact hWS
  have hIn (j : D) : wp j ∈ Submodule.span ℂ (Set.range w) := by
    have h : lift (wp j) ∈ W := hWP (hPS ▸ Submodule.subset_span ⟨j,rfl⟩)
    rw [← hMap] at h
    obtain ⟨v,hv,he⟩ := h
    exact (funext (fun b => congrFun he (.inl b)) : v = wp j) ▸ hv
  let wc : C → B → ℂ := fun _ => 0
  obtain ⟨W₁,W₂,_,_,hread⟩ := x2_cotype_fixed_mark_coordinates1741 (T:=T) w wp wc hIn
    (fun _ => Submodule.zero_mem _)
  let WB : Matrix B A ℂ := fun i j => w j i
  have hCol : (cotypeBasicLift1444 (T:=T) WB * W₁).col =
      fun i => lift (wp i) := funext hread
  apply x2_physical_source_only2033 s d z anchor star WB W₁ W₂ e hs hw (hCol.symm ▸ hwp) hDs
  rw [hCol]
  change Disjoint ((Submodule.span ℂ (Set.range (fun j => lift (wp j)))).map
    (markedPhysicalDiagonal1352 s (s (.inr star))))
    (Submodule.span ℂ (Set.range (fun j => lift (w j))))
  rw [hWS,hPS]
  exact hd

#print axioms x2_physical_source_basis2033
end RectangularH3.X2
