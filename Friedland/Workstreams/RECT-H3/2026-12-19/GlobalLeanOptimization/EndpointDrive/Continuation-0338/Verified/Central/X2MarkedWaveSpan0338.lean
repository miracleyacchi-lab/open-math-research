import X2StarlessWave2253
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B Q T I H : Type*} [Field k] [Infinite k]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype I]
  [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "F" => (B ⊕ (Q ⊕ T))
local notation "Dom" => (F → k)

omit [Infinite k] [Fintype Q] [Fintype T] [DecidableEq B] [DecidableEq Q] [DecidableEq T] in
/-- Original basic labels, not free replacement coordinates. The actual
negative wave span is exactly the mapped positive slope-diagonal span. -/
theorem marked_wave_span_eq0338 {U : Type*}
    (s : F→k) (s₀ : k) (v : U→B→k) :
    span k (Set.range (ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) s₀ ∘ v)) =
      (span k (Set.range (fun u=>Sum.elim (v u) (fun _ : Q⊕T=> (0:k))))).map
        (coordinateDiagonal (slopeDiagonal0113 s s₀)) := by
  rw [Submodule.map_span,←Set.range_comp]
  let f : U→Dom := fun u=>
    (coordinateDiagonal (slopeDiagonal0113 s s₀)) (Sum.elim (v u) (fun _ : Q⊕T=>0))
  have he : ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) s₀ ∘ v = fun u=>-(f u) :=
    funext (fun u=>x2_starless_wave_diag2253 s s₀ (v u))
  rw [he]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact Submodule.neg_mem _ (subset_span ⟨u,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    have h : -(f u) ∈ span k (Set.range (fun u=>-(f u))) := subset_span ⟨u,rfl⟩
    change f u ∈ span k (Set.range (fun u=>-(f u)))
    simpa only [neg_neg] using Submodule.neg_mem _ h


#print axioms marked_wave_span_eq0338
end RectangularH3.X2
