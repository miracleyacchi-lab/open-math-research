import PencilSteinerExpandedGrid
import MatchingCovers

namespace RectangularH3.ShortPencil.Steiner

/-- Index a head order by t = 3*s+1. A remainder of one or two on the
sliced axis is handled by projecting the same-rank witness from 3*n. -/
def catalogSlices (c : ℕ) := (c+2)/3

def catalogHead (s : ℕ) := 3*s+1

def CatalogGate (s a b c r : ℕ) : Prop :=
  let t := catalogHead s
  let p := (a-t)%3
  let q := (b-t)%3
  t≤a ∧ t≤b ∧ catalogSlices c*t≤r ∧
    3*(a*b)+(if p+q≤2 then 0 else p+q)≤3*r+t*L a b

instance (s a b c r : ℕ) : Decidable (CatalogGate s a b c r) := by
  unfold CatalogGate
  infer_instance

theorem catalog_gate_grid {s m a b c r : ℕ}
    (hs : 0<s) (D : Design (3*s+1) m) (H : CatalogGate s a b c r) :
    GridSpan a b c r := by
  obtain ⟨ha,hb,hm,hcost⟩ := H
  let t := catalogHead s
  let d := (a-t)/3
  let f := (b-t)/3
  let p := (a-t)%3
  let q := (b-t)%3
  let n := catalogSlices c
  have hA : a=3*s+1+3*d+p := by dsimp [d,p,t,catalogHead] at *; omega
  have hB : b=3*s+1+3*f+q := by dsimp [f,q,t,catalogHead] at *; omega
  have hproj : c≤3*n := by dsimp [n,catalogSlices]; omega
  have ht : t=3*s+1 := rfl
  change 3*(a*b)+(if p+q≤2 then 0 else p+q)≤3*r+t*L a b at hcost
  apply grid_of_complex
  apply span_project_last hproj
  apply complex_of_grid
  rw [hA,hB]
  by_cases hsmall : p+q≤2
  · rw [if_pos hsmall,Nat.add_zero] at hcost
    apply grid_expanded_le_two (d:=d) (f:=f) (p:=p) (q:=q) hs D hm hsmall
    rwa [←hA,←hB]
  · rw [if_neg hsmall] at hcost
    apply grid_expanded (d:=d) (f:=f) (p:=p) (q:=q) hs D hm
    rwa [←hA,←hB]

/-- Predicate computed from a finite list of candidate head indices;
the associated design proofs are checked separately by CatalogSound. -/
def CatalogOrientation (S : List ℕ) (a b c r : ℕ) : Prop :=
  S.any (fun s => decide (CatalogGate s a b c r)) = true

def CatalogCertified (S : List ℕ) (a b c : ℕ) : Prop :=
  let r := expected a b c
  CatalogOrientation S a b c r ∨ CatalogOrientation S a c b r ∨ CatalogOrientation S b c a r

def CatalogSound (S : List ℕ) : Prop :=
  ∀ s∈S, 0<s ∧ ∃ m, Nonempty (Design (3*s+1) m)

instance (S : List ℕ) (a b c : ℕ) : Decidable (CatalogCertified S a b c) := by
  unfold CatalogCertified CatalogOrientation
  infer_instance

theorem catalog_orientation_grid {S : List ℕ} (H : CatalogSound S) {a b c r : ℕ}
    (h : CatalogOrientation S a b c r) : GridSpan a b c r := by
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  obtain ⟨hs',m,⟨D⟩⟩ := H s hs
  exact catalog_gate_grid hs' D (of_decide_eq_true h)

theorem catalog_certified_grid {S : List ℕ} (H : CatalogSound S) {a b c : ℕ}
    (h : CatalogCertified S a b c) : GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact catalog_orientation_grid H h
  · exact Boundary.Matching.swap_last (catalog_orientation_grid H h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (catalog_orientation_grid H h))

#print axioms catalog_gate_grid
#print axioms catalog_certified_grid
end RectangularH3.ShortPencil.Steiner
