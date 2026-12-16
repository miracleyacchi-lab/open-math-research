import DirectedGate27
import DirectedSixStrips28

namespace RectangularH3.ShortPencil.Steiner.Directed
open MvPolynomial

/-- An exact, unpadded three-plane gate for every q≡0,1 modulo three
from q=4, with even heads furnished by actual rectangle charts. -/
theorem zero_one_mod_three_grid {a b c q r : ℕ} (hab : a≤b) (hc : c≠1)
    (hq : q%3≤1) (h0 : 4≤q) (ha : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hmark : c*q≤3*r) : GridSpan a b c r := by
  classical
  by_cases h1 : q%3=1
  · exact one_mod_three_grid hab hc h1 h0 ha hcost hmark
  by_cases h3 : q%6=3
  · exact unpadded_head_grid hab hc (show AdmissibleHead q from ⟨by omega,.inr h3⟩)
      (by omega) ha hcost hmark
  let n := q/6
  have hq6 : q=3*(2*n) := by unfold n; omega
  have hqpos : 0<n := by unfold n; omega
  let p := 4*n
  have hp : 3*p=2*q := by unfold p; omega
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  have hmarked : 3*(u*p+v*q)≤3*r := by
    calc
      _ = u*(3*p)+3*v*q := by ring
      _ = c*q := by rw [hp,hcv]; ring
      _ ≤ _ := hmark
  have hpair : 2*(a*b)≤2*r+p*L a b := by
    have h := congrArg (fun t => t*L a b) hp
    rw [Nat.mul_assoc 3 p,Nat.mul_assoc 2 q] at h
    omega
  obtain ⟨P,fp,mark,hP,hF⟩ :=
    Hetero.pair_local (by unfold p; omega : 3≤p) (by unfold p; omega : p≤a) hab hpair
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Fin (3*(2*n)))≤r := by
    rw [hP,Fintype.card_fin,←hq6]
    omega
  have hG := Hetero.join_mix hM mark (moment (t:=3*(2*n))) hF
    (Six.six_local hqpos (by rwa [←hq6]) (by rw [←hq6]; exact ha.trans hab)
      (by rwa [←hq6]))
  rw [hcv]
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using hG

def choice28 (a c r : ℕ) := if (cap a c r)%3=2 then cap a c r-1 else cap a c r
def Gate28 (a b c r : ℕ) : Prop :=
  a≤b ∧ 2≤c ∧ 4≤cap a c r ∧ 3*(a*b)≤3*r+choice28 a c r*L a b
def Certified28 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate28 a b c r ∨ Gate28 a c b r ∨ Gate28 b c a r
instance (a b c r : ℕ) : Decidable (Gate28 a b c r) := by unfold Gate28; infer_instance
instance (a b c : ℕ) : Decidable (Certified28 a b c) := by unfold Certified28; infer_instance

theorem gate_iff28 {a b c r : ℕ} :
    Gate28 a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, 4≤q ∧ q%3≤1 ∧ q≤a ∧
      3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r := by
  constructor
  · rintro ⟨hab,hc,hcap,hco⟩
    have hq : choice28 a c r≤cap a c r := by unfold choice28; split <;> omega
    have hA : choice28 a c r≤a := hq.trans (min_le_left _ _)
    have hR : choice28 a c r≤3*r/c := hq.trans (min_le_right _ _)
    refine ⟨hab,hc,choice28 a c r,?_,?_,hA,hco,?_⟩
    · unfold choice28; split <;> omega
    · unfold choice28; split <;> omega
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp hR
  · rintro ⟨hab,hc,q,hq,hmod,hqa,hco,hm⟩
    have hcap : q≤cap a c r := by
      apply le_min hqa
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    have hl : q≤choice28 a c r := by unfold choice28; split <;> omega
    exact ⟨hab,hc,hq.trans hcap,hco.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩

theorem gate_grid28 {a b c r : ℕ} (h : Gate28 a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,hq,hmod,hqa,he,hr⟩ := gate_iff28.mp h
  exact zero_one_mod_three_grid hab (by omega) hmod hq hqa he hr

theorem certified_grid28 {a b c : ℕ} (h : Certified28 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact gate_grid28 h
  · exact Boundary.Matching.swap_last (gate_grid28 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (gate_grid28 h))

theorem certified28_of_certified27 {a b c : ℕ} (h : Certified a b c) : Certified28 a b c := by
  have H {a b c r : ℕ} (h : Gate a b c r) : Gate28 a b c r := by
    obtain ⟨hab,hc,q,hq,hmod,hqa,he,hr⟩ := gate_iff.mp h
    exact gate_iff28.mpr ⟨hab,hc,q,hq,by omega,hqa,he,hr⟩
  rcases h with h|h|h
  · exact .inl (H h)
  · exact .inr (.inl (H h))
  · exact .inr (.inr (H h))

#print axioms zero_one_mod_three_grid
#print axioms gate_iff28
#print axioms certified_grid28
#print axioms certified28_of_certified27
end RectangularH3.ShortPencil.Steiner.Directed
