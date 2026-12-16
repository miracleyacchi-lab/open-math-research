import MatchingMultiples
import BoundaryPlateau

/-!
Exact, unrounded entry data for the long part of FORTYEIGHT.
The first height cut is forced by the critical quotient itself. The
two floor parameters coincide once the checked matching gate is excluded.
No assertion about a tangent witness is inferred from these inequalities.
-/
namespace RectangularH3.FortyEight
open Boundary Boundary.Matching
variable {a b c : ℕ}

theorem rank_bounds (hs : Strict a b c) (hl : L a b < c) :
    deficit a b c < expected a b c ∧
    deficit a b c * c ≤ expected a b c * L a b ∧
    expected a b c * L a b < deficit a b c * c + L a b + c := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hL : 0 < L a b := by unfold L; omega
  have hr := expected_pos_lt_product hs
  have hE : 0 < deficit a b c := by unfold deficit; omega
  obtain ⟨lo,hi⟩ := (critical_plateau (by omega) hr.1 hr.2.le
    (by omega : 0 < L a b + c)).mp rfl
  change (expected a b c-1)*L a b < (deficit a b c+1)*c at lo
  change deficit a b c*c ≤ expected a b c*L a b at hi
  refine ⟨Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left hl hE).trans_le hi),hi,?_⟩
  rw [Nat.add_mul,Nat.one_mul] at lo
  have he : expected a b c*L a b = (expected a b c-1)*L a b + L a b := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hr.1]
    ring
  omega

theorem thick_bounds (hs : Strict a b c) (hl : L a b < c)
    (ht : 3*b < deficit a b c) :
    7 ≤ a ∧ 3*(L a b+c) < a*L a b ∧ 2*deficit a b c < a*b := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := expected_pos_lt_product hs
  have hL : 0 < L a b := by unfold L; omega
  have ⟨he,hc,_⟩ := rank_bounds hs hl
  have hp : deficit a b c + expected a b c = a*b := by unfold deficit; omega
  have he' : 2*deficit a b c < a*b := by omega
  have h6 : 6*b < a*b := by omega
  refine ⟨Nat.lt_of_mul_lt_mul_right h6,?_,he'⟩
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  calc
    3*(L a b+c)*b = (3*b)*(L a b+c) := by ring
    _ < deficit a b c*(L a b+c) := Nat.mul_lt_mul_of_pos_right ht (by omega)
    _ ≤ (deficit a b c + expected a b c)*L a b := by
      rw [Nat.mul_add,Nat.add_mul]
      exact Nat.add_le_add_left hc _
    _ = a*L a b*b := by rw [hp]; ring

/-- s = floor(E/L); Y = E mod L; δ = r mod c. -/
structure Budget (a b c s Y δ : ℕ) : Prop where
  splitE : deficit a b c = s*L a b + Y
  splitR : expected a b c = s*c + δ
  layerPos : 1 ≤ s
  layerTop : 2*s+1 ≤ a
  yPos : 0 < Y
  yLt : Y < L a b
  gap : Y < δ
  deltaLt : δ < c
  slackLo : Y*c ≤ δ*L a b
  slackHi : δ*L a b < Y*c + L a b + c

theorem budget_of_unmatched (hs : Strict a b c) (hl : L a b < c)
    (ht : 3*b < deficit a b c) (hm : ¬ Covers a b c) :
    Budget a b c (deficit a b c / L a b) (deficit a b c % L a b) (expected a b c % c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hL : 0 < L a b := by unfold L; omega
  have hbL : b ≤ L a b := by unfold L; omega
  have hEL : L a b ≤ deficit a b c := by unfold L; omega
  have hc : 0 < c := by omega
  let r := expected a b c
  let E := deficit a b c
  let s := E / L a b
  let Y := E % L a b
  let δ := r % c
  have he : E = s * L a b + Y := by
    rw [Nat.mul_comm s]
    exact (Nat.div_add_mod _ _).symm
  have hy : Y < L a b := Nat.mod_lt _ hL
  have hy0 : 0 < Y := by
    by_contra! h
    exact hm (cover_of_multiple_deficit (t := s) hs (show E = s*L a b by omega))
  have hδ : δ < c := Nat.mod_lt _ hc
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le hL).mpr (by simpa)
  have hsL : s*L a b ≤ E := by omega
  have h2 : 2*s < a := Nat.lt_of_mul_lt_mul_right (calc
    2*s*b = 2*(s*b) := by ring
    _ ≤ 2*E := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left s hbL).trans hsL)
    _ < a*b := (thick_bounds hs hl ht).2.2)
  obtain ⟨_,hlo,hhi⟩ := rank_bounds hs hl
  change E*c ≤ r*L a b at hlo
  change r*L a b < E*c + L a b + c at hhi
  have hsC : s*c ≤ r := Nat.le_of_mul_le_mul_right (calc
    s*c*L a b = s*L a b*c := by ring
    _ ≤ E*c := Nat.mul_le_mul_right _ hsL
    _ ≤ r*L a b := hlo) hL
  have hn : r < (s+1)*c := by
    by_contra! hslot
    have hp : c*(s+1) ≤ r := by rwa [Nat.mul_comm]
    have hf := third_owners_fit hs hp
    apply hm
    refine Or.inl ((gate_iff_exists hc).mpr ⟨s+1,hf,hf.trans hb,hp,?_⟩)
    have hsum : E+r = a*b := Nat.sub_add_cancel (expected_pos_lt_product hs).2.le
    change a*b ≤ r+(s+1)*L a b
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hdr : r / c = s := Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc).mpr hn))
    ((Nat.le_div_iff_mul_le hc).mpr hsC)
  have hr : r = s*c + δ := by
    rw [← hdr,Nat.mul_comm (r/c)]
    exact (Nat.div_add_mod _ _).symm
  rw [he,hr,Nat.add_mul,Nat.add_mul, show s*c*L a b = s*L a b*c by ring] at hlo hhi
  have hlo' : Y*c ≤ δ*L a b := by omega
  have hyδ : Y < δ :=
    Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left hl hy0).trans_le hlo')
  have hhi' : δ*L a b < Y*c + L a b + c := by omega
  exact ⟨he,hr,hs1,h2,hy0,hy,hyδ,hδ,hlo',hhi'⟩

#print axioms rank_bounds
#print axioms thick_bounds
#print axioms budget_of_unmatched
end RectangularH3.FortyEight
