import ModTwoLocal29
import DirectedGeneral28

/-! Mixed true slices cover q≡2 as soon as the two- and three-plane
owner counts fit. In particular, of the ordinary unpadded inequalities
only the slack-one, c≡1 class may still need the four-plane correction. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open MvPolynomial

theorem mod_two_shared {a b c r q p : ℕ} (hab : a≤b) (hc : c≠1)
    (h2 : q%3=2) (h0 : 4≤q) (ha : q≤a)
    (hp : 3≤p) (hpa : p≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b)
    (hpair : 2*(a*b)≤2*r+p*L a b)
    (hm : minPairPlanes c*p+maxTriplePlanes c*q≤r) : GridSpan a b c r := by
  classical
  let n := (q-5)/3
  have hq : q=ModTwo.t n := by unfold ModTwo.t n; omega
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hpair
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Fin (ModTwo.t n))≤r := by
    rw [hP,Fintype.card_fin,←hq]
    exact hm
  have hG := Hetero.join_mix hM mark (moment (t:=ModTwo.t n)) hF
    (ModTwo.actual_local (by rwa [←hq]) (by rw [←hq]; exact ha.trans hab)
      (by rwa [←hq]))
  rw [hcv]
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using hG

def Ready29 (a b c q r : ℕ) : Prop :=
  q%3 ≠ 2 ∨ c%3 ≠ 1 ∨ c*q+1 ≠ 3*r ∨ 2*(a*b)≤2*r+(2*q/3)*L a b
instance (a b c q r : ℕ) : Decidable (Ready29 a b c q r) := by unfold Ready29; infer_instance

theorem all_residues_grid {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (h0 : 4≤q) (ha : q≤a) (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hready : Ready29 a b c q r) : GridSpan a b c r := by
  by_cases h2 : q%3=2
  · let u := minPairPlanes c
    let v := maxTriplePlanes c
    have hcv : c=2*u+3*v := by
      unfold u v maxTriplePlanes minPairPlanes
      split <;> omega
    by_cases small : 2*(a*b)≤2*r+(2*q/3)*L a b
    · let p := 2*q/3
      have hp : 3*p+1=2*q := by unfold p; omega
      apply mod_two_shared hab hc h2 h0 ha (show 3≤p by unfold p; omega)
        (by unfold p; omega) hcost small
      have step : 3*(u*p+v*q)+u = c*q := by
        calc
          _ = u*(3*p+1)+3*v*q := by ring
          _ = _ := by rw [hp,hcv]; ring
      change u*p+v*q≤r
      omega
    · let p := (2*q+2)/3
      have hp : 3*p=2*q+2 := by unfold p; omega
      have hpair : 2*(a*b)≤2*r+p*L a b := by
        have he := Nat.mul_le_mul_right (L a b) (show 2*q≤3*p by omega)
        rw [Nat.mul_assoc 2 q,Nat.mul_assoc 3 p] at he
        omega
      have hbudget : c*q+2*u≤3*r := by
        have hmul := Nat.mul_mod c q 3
        rw [h2] at hmul
        unfold Ready29 at hready
        unfold u minPairPlanes
        split <;> omega
      apply mod_two_shared hab hc h2 h0 ha (show 3≤p by unfold p; omega)
        (by unfold p; omega) hcost hpair
      have step : 3*(u*p+v*q) = c*q+2*u := by
        calc
          _ = u*(3*p)+3*v*q := by ring
          _ = _ := by rw [hp,hcv]; ring
      change u*p+v*q≤r
      omega
  · exact zero_one_mod_three_grid hab hc (by omega) h0 ha hcost hm

def choice29 (a b c r : ℕ) :=
  let q := cap a c r
  if Ready29 a b c q r then q else q-1

def Gate29 (a b c r : ℕ) : Prop :=
  a≤b ∧ 2≤c ∧ 4≤cap a c r ∧ 3*(a*b)≤3*r+choice29 a b c r*L a b

def Certified29 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate29 a b c r ∨ Gate29 a c b r ∨ Gate29 b c a r

instance (a b c r : ℕ) : Decidable (Gate29 a b c r) := by unfold Gate29; infer_instance
instance (a b c : ℕ) : Decidable (Certified29 a b c) := by unfold Certified29; infer_instance

theorem gate_iff29 {a b c r : ℕ} :
    Gate29 a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, 4≤q ∧ q≤a ∧ 3*(a*b)≤3*r+q*L a b ∧
      c*q≤3*r ∧ Ready29 a b c q r := by
  constructor
  · rintro ⟨hab,hc,hcap,hco⟩
    have hq : choice29 a b c r≤cap a c r := by unfold choice29; dsimp; split <;> omega
    have hA : choice29 a b c r≤a := hq.trans (min_le_left _ _)
    have hR : choice29 a b c r≤3*r/c := hq.trans (min_le_right _ _)
    refine ⟨hab,hc,choice29 a b c r,?_,hA,hco,?_,?_⟩
    · unfold choice29
      dsimp
      split
      · exact hcap
      · rename_i h
        unfold Ready29 at h
        omega
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp hR
    · unfold choice29
      dsimp
      split
      · assumption
      · rename_i h
        unfold Ready29 at h
        exact .inl (by omega)
  · rintro ⟨hab,hc,q,hq,hqa,hco,hm,hready⟩
    have hcap : q≤cap a c r := by
      apply le_min hqa
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    have hl : q≤choice29 a b c r := by
      unfold choice29
      dsimp
      split
      · exact hcap
      · rename_i h
        have hne : q ≠ cap a c r := by intro e; exact h (e ▸ hready)
        omega
    exact ⟨hab,hc,hq.trans hcap,hco.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩

theorem gate_grid29 {a b c r : ℕ} (h : Gate29 a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,hq,hqa,he,hr,hready⟩ := gate_iff29.mp h
  exact all_residues_grid hab (by omega) hq hqa he hr hready

theorem certified_grid29 {a b c : ℕ} (h : Certified29 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact gate_grid29 h
  · exact Boundary.Matching.swap_last (gate_grid29 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (gate_grid29 h))

theorem certified29_of_certified28 {a b c : ℕ} (h : Certified28 a b c) : Certified29 a b c := by
  have H {a b c r : ℕ} (h : Gate28 a b c r) : Gate29 a b c r := by
    obtain ⟨hab,hc,q,hq,hmod,hqa,he,hr⟩ := gate_iff28.mp h
    exact gate_iff29.mpr ⟨hab,hc,q,hq,hqa,he,hr,.inl (by omega)⟩
  rcases h with h|h|h
  · exact .inl (H h)
  · exact .inr (.inl (H h))
  · exact .inr (.inr (H h))

#print axioms mod_two_shared
#print axioms all_residues_grid
#print axioms gate_iff29
#print axioms certified_grid29
#print axioms certified29_of_certified28
end RectangularH3.ShortPencil.Steiner.Directed
