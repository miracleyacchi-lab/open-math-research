import SteinerCoupledGrid24
import SteinerCatalog23

namespace RectangularH3.ShortPencil.Steiner
noncomputable section

/-- All matrix-axis residues use the same exact budget. Only the third
axis is padded up to a multiple of three; the resulting rank is not changed. -/
def ResolvedGate (s a b c r : ℕ) : Prop :=
  let t := catalogHead s
  t≤a ∧ t≤b ∧ catalogSlices c*t≤r ∧ 3*(a*b)≤3*r+t*L a b

instance (s a b c r : ℕ) : Decidable (ResolvedGate s a b c r) := by
  unfold ResolvedGate
  infer_instance

theorem resolved_gate_grid {s m a b c r : ℕ}
    (hs : 0<s) (D : Design (3*s+1) m) (H : ResolvedGate s a b c r) :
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
  have hp : p≤2 := by dsimp [p]; omega
  have hq : q≤2 := by dsimp [q]; omega
  apply grid_of_complex
  apply span_project_last hproj
  apply complex_of_grid
  rw [hA,hB]
  apply grid_all_residues (d:=d) (f:=f) (p:=p) (q:=q) hs D hp hq hm
  rwa [←hA,←hB]

def ResolvedOrientation (S : List ℕ) (a b c r : ℕ) : Prop :=
  S.any (fun s => decide (ResolvedGate s a b c r)) = true

def ResolvedCertified (S : List ℕ) (a b c : ℕ) : Prop :=
  let r := expected a b c
  ResolvedOrientation S a b c r ∨ ResolvedOrientation S a c b r ∨ ResolvedOrientation S b c a r

instance (S : List ℕ) (a b c : ℕ) : Decidable (ResolvedCertified S a b c) := by
  unfold ResolvedCertified ResolvedOrientation
  infer_instance

theorem resolved_orientation_grid {S : List ℕ} (H : CatalogSound S) {a b c r : ℕ}
    (h : ResolvedOrientation S a b c r) : GridSpan a b c r := by
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  obtain ⟨hs',m,⟨D⟩⟩ := H s hs
  exact resolved_gate_grid hs' D (of_decide_eq_true h)

theorem resolved_certified_grid {S : List ℕ} (H : CatalogSound S) {a b c : ℕ}
    (h : ResolvedCertified S a b c) : GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact resolved_orientation_grid H h
  · exact Boundary.Matching.swap_last (resolved_orientation_grid H h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (resolved_orientation_grid H h))

#print axioms resolved_gate_grid
#print axioms resolved_certified_grid
end
end RectangularH3.ShortPencil.Steiner
