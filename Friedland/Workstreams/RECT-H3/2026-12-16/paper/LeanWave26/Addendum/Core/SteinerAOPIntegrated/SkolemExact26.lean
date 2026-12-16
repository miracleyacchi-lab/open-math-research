import SkolemGate25
import SkolemParity25

namespace RectangularH3.ShortPencil.Steiner

/-- The exact family of indices with a witness for the resolved 3s+1
construction is the positive even indices. No classification theorem
is assumed: necessity uses only the two fields of Design. -/
theorem design_iff_even {s : ℕ} (hs : 0<s) :
    (∃ m, Nonempty (Design (3*s+1) m)) ↔ ∃ n, 0<n ∧ s=2*n := by
  constructor
  · rintro ⟨m,⟨D⟩⟩
    have h := Skolem.head_odd (by omega : 0<3*s+1) D.line D.cover D.budget
    exact ⟨s/2,by omega,by omega⟩
  · rintro ⟨n,hn,rfl⟩
    exact Skolem.design hn

/-- Completeness over all possible designs, not only the constructed ones. -/
theorem skolem_all_designs {a b c r : ℕ} :
    SkolemGate a b c r ↔
      ∃ s m, 0<s ∧ Nonempty (Design (3*s+1) m) ∧ ResolvedGate s a b c r := by
  rw [skolem_gate_optimal]
  constructor
  · rintro ⟨n,hn,hg⟩
    obtain ⟨m,D⟩ := Skolem.design hn
    exact ⟨2*n,m,by omega,D,hg⟩
  · rintro ⟨s,m,hs,D,hg⟩
    obtain ⟨n,hn,rfl⟩ := (design_iff_even hs).mp ⟨m,D⟩
    exact ⟨n,hn,hg⟩

theorem skolem_of_resolved {K : List ℕ} (sound : CatalogSound K)
    {a b c r : ℕ} (h : ResolvedOrientation K a b c r) : SkolemGate a b c r := by
  obtain ⟨s,hs,hg⟩ := List.any_eq_true.mp h
  obtain ⟨hp,m,D⟩ := sound s hs
  exact skolem_all_designs.mpr ⟨s,m,hp,D,of_decide_eq_true hg⟩

theorem skolem_of_catalog {K : List ℕ} (sound : CatalogSound K)
    {a b c r : ℕ} (h : CatalogOrientation K a b c r) : SkolemGate a b c r := by
  obtain ⟨s,hs,hg⟩ := List.any_eq_true.mp h
  obtain ⟨hp,m,D⟩ := sound s hs
  obtain ⟨ha,hb,hm,hc⟩ := of_decide_eq_true hg
  exact skolem_all_designs.mpr ⟨s,m,hp,D,ha,hb,hm,(Nat.le_add_right _ _).trans hc⟩

#print axioms skolem_all_designs
#print axioms skolem_of_catalog
end RectangularH3.ShortPencil.Steiner

