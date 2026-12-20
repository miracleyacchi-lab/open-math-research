import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FiveCorePoles
/-- The two repeated source heights occur only for an extra target column. -/
def polesHeight (n m u : ℕ) : ℕ := if m = n+1 ∧ u=1 then 0 else u

/-- Integer coordinates of the literal vector F_v x_{u0} in POLES §4.
The extra-column planar displacement (1,2,0) avoids both forbidden
lines. Source/target labels start at zero, so C₀=0. -/
def polesHitPoint (n m u v : ℕ) : ℤ × ℤ × ℤ :=
  if v < n then
    (10*((u:ℤ)-v), 20*((u:ℤ)-v), 1+30*((polesHeight n m u:ℤ)-polesHeight n m v))
  else (10*(u:ℤ)+1,20*(u:ℤ)+2,30*(polesHeight n m u:ℤ))

def polesHit (n m u v : ℕ) (t : Fin 3) : Prop :=
  match t.val with
  | 0 => (polesHitPoint n m u v).1 = 0
  | 1 => (polesHitPoint n m u v).2.1 = 0
  | _ => (polesHitPoint n m u v).2.2 = 0

/-- Exact zero-coordinate hit roster, not just a bound on the number of hits. -/
theorem poles_original_hit_iff {n m u v : ℕ} {t : Fin 3}
    (_hu : u<n) (hv : v<m) (hm : m≤n+1) :
    polesHit n m u v t ↔
      (v<n ∧ u=v ∧ t.val<2) ∨ (v=n ∧ u<2 ∧ t.val=2) := by
  have ht := t.isLt
  have ht' : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
  by_cases h : v < n
  · rcases ht' with h0|h1|h2
    · simp [polesHit,polesHitPoint,h,h0]; omega
    · simp [polesHit,polesHitPoint,h,h1]; omega
    · simp [polesHit,polesHitPoint,h,h2]
      omega
  · have he : v=n := by omega
    have he' : m=n+1 := by omega
    rcases ht' with h0|h1|h2
    · simp [polesHit,polesHitPoint,h,h0]; omega
    · simp [polesHit,polesHitPoint,h,h1]; omega
    · have hz : (30 : ℤ) * (polesHeight n m u : ℤ) = 0 ↔ u < 2 := by
        by_cases hu' : u=1
        · simp [polesHeight,he',hu']
        · simp [polesHeight,he',hu']; omega
      simpa [polesHit,polesHitPoint,h,h2,he] using hz

/-- Distinct source pairs never compete for the same coordinate
of an additional hit. -/
theorem poles_original_hit_unique_target {n m u v v' : ℕ} {t : Fin 3}
    (hu : u<n) (hv : v<m) (hv' : v'<m) (hm : m≤n+1)
    (h : polesHit n m u v t) (h' : polesHit n m u v' t) : v=v' := by
  rcases (poles_original_hit_iff hu hv hm).mp h with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
    rcases (poles_original_hit_iff hu hv' hm).mp h' with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

/-- The paired coefficients are half the sum and difference of the
two surviving coordinates. Both doubled coefficients are nonzero. -/
theorem poles_hit_paired_coefficients {n m u v : ℕ} {t : Fin 3}
    (hu : u<n) (hv : v<m) (hm : m≤n+1) (h : polesHit n m u v t) :
    let p := polesHitPoint n m u v
    let x := if t.val=0 then p.2.1 else p.1
    let y := if t.val=2 then p.2.1 else p.2.2
    x+y≠0 ∧ x-y≠0 := by
  rcases (poles_original_hit_iff hu hv hm).mp h with ⟨hn,rfl,ht⟩ | ⟨rfl,_,ht⟩
  · have hh : t.val=0 ∨ t.val=1 := by omega
    rcases hh with h0|h1
    · simp [polesHitPoint,hn,h0]
    · simp [polesHitPoint,hn,h1]
  · simp [polesHitPoint,ht]
    omega

/-- For every target column there are two hits with different (source,
plane) labels, including the extra-column boundary case. -/
theorem poles_original_two_hits {n m v : ℕ} (hv : v<m) (hm : m≤n+1)
    (hextra : m=n+1 → 2≤n) :
    ∃ u u' : Fin n, ∃ t t' : Fin 3,
      (u,t) ≠ (u',t') ∧ polesHit n m u.val v t ∧ polesHit n m u'.val v t' := by
  by_cases h : v<n
  · refine ⟨⟨v,h⟩,⟨v,h⟩,0,1,?_,?_,?_⟩
    · intro he
      have hz := congrArg (fun p : Fin n × Fin 3 => p.2.val) he
      change 0 = 1 at hz
      omega
    · exact (poles_original_hit_iff h hv hm).mpr (Or.inl ⟨h,rfl,by decide⟩)
    · exact (poles_original_hit_iff h hv hm).mpr (Or.inl ⟨h,rfl,by decide⟩)
  · have hvn : v=n := by omega
    have hn : 2≤n := hextra (by omega)
    have h0 : 0<n := by omega
    have h1 : 1<n := by omega
    refine ⟨⟨0,h0⟩,⟨1,h1⟩,2,2,?_,?_,?_⟩
    · intro he
      have hz := congrArg (fun p : Fin n × Fin 3 => p.1.val) he
      change 0 = 1 at hz
      omega
    · exact (poles_original_hit_iff h0 hv hm).mpr (Or.inr ⟨hvn,by decide,rfl⟩)
    · exact (poles_original_hit_iff h1 hv hm).mpr (Or.inr ⟨hvn,by decide,rfl⟩)

#print axioms poles_original_hit_iff
#print axioms poles_hit_paired_coefficients
#print axioms poles_original_two_hits
end RectangularH3.FiveCorePoles
