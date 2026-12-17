import NearToken131
import EarlyPacketLadder97

/-! Connect the exact numeric token index to the actual plain-ladder
kernel row. The box on the conclusion is a consequence of the genuine
tangent degeneration, with one common coreSpace per mark family. -/
namespace RectangularH3.Packet
open RectangularH3.SmallWide.Near131
open Matrix
noncomputable section

/-- The concrete earliest-point embedding which the genuine kernel
construction evaluates is exactly the incidence list counted by the
paper. In particular no term from an unselected or owned radial is
counted as a derivative. -/
theorem earliest_iff_chooses131 {p D : ℕ} (hp : D ≤ p) (i j : Fin (p+1)) :
    (∃ t : Fin D, packetPick97 hp i t = j) ↔ chooses D i.val j.val := by
  constructor
  · rintro ⟨t,rfl⟩
    let v : Fin p := Fin.castLE hp t
    change chooses D i.val (i.succAbove v).val
    have ht := t.isLt
    change v.val < D at ht
    by_cases hi : v.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt i _ hi]
      have hl : v.val < i.val := hi
      change v.val ≠ i.val ∧ (v.val < D ∨ v.val = D ∧ i.val < D)
      omega
    · have hi' : i ≤ v.castSucc := le_of_not_gt hi
      rw [Fin.succAbove_of_le_castSucc i _ hi']
      have hl : i.val ≤ v.val := hi'
      change v.val+1 ≠ i.val ∧ (v.val+1 < D ∨ v.val+1 = D ∧ i.val < D)
      omega
  · rintro ⟨hne,hbound⟩
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg Fin.val h))
    have hv : v.val < D := by
      by_cases hi : v.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt i _ hi] at hbound
        change v.val < D ∨ v.val = D ∧ i.val < D at hbound
        have hl : v.val < i.val := hi
        omega
      · rw [Fin.succAbove_of_le_castSucc i _ (le_of_not_gt hi)] at hbound
        change v.val+1 < D ∨ v.val+1 = D ∧ i.val < D at hbound
        omega
    exact ⟨⟨v.val,hv⟩,rfl⟩

def chosenToken131 {p D : ℕ} (hp : D ≤ p) (i : Fin (p+1)) (t : Fin D) : Fin D :=
  ⟨min i.val (packetPick97 hp i t).val, by
    let j : Fin p := Fin.castLE hp t
    by_cases hi : j.castSucc < i
    · have he : packetPick97 hp i t = i.succAbove j := rfl
      rw [he,Fin.succAbove_of_castSucc_lt i _ hi]
      change min i.val t.val < D
      exact (min_le_right _ _).trans_lt t.isLt
    · have he : packetPick97 hp i t = i.succAbove j := rfl
      rw [he,Fin.succAbove_of_le_castSucc i _ (le_of_not_gt hi)]
      have hh : i.val ≤ t.val := le_of_not_gt hi
      exact (min_le_left _ _).trans_lt (hh.trans_lt t.isLt)⟩

theorem chosenToken_left_index {p D : ℕ} (hp : D ≤ p) (i : Fin (p+1)) (t : Fin D)
    (h : i < packetPick97 hp i t) :
    (Fin.castLE (show D ≤ p+1 by omega) (chosenToken131 hp i t)) = i := by
  apply Fin.ext
  exact min_eq_left h.le

theorem chosenToken_right_index {p D : ℕ} (hp : D ≤ p) (i : Fin (p+1)) (t : Fin D)
    (h : packetPick97 hp i t ≤ i) :
    (Fin.castLE (show D ≤ p+1 by omega) (chosenToken131 hp i t)) = packetPick97 hp i t := by
  apply Fin.ext
  exact min_eq_right h

theorem colored_plain_genuine {a b c m r : ℕ} {s D p : ℕ}
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a) (hh : Function.Injective h)
    (j : Fin m ↪ Fin r) (u : Fin s → Fin r)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (hsum : b-s+D=m)
    (cat : Fin (p+1) ↪ Fin m) (hp : D ≤ p)
    (howner : ∀ l i, x (j l) = x (j (cat i)))
    (hfull : ∀ l i, f (j l) = f (j (cat i)))
    (hu : ∀ l i, x (u l) = f (j (cat i)))
    (hcluster : ∀ i k, d (j (cat i)) = d (j (cat k)))
    (hsame : ∀ l i, d (j l) = d (j (cat i)) → l ∈ Set.range cat)
    (horder : StrictMono (fun i => h (j (cat i))))
    (color : Fin D → Coords a)
    (hink : ∀ t, E (j (cat (Fin.castLE (show D ≤ p+1 by omega) t))) = color t) :
    ∀ i t, box (color (chosenToken131 hp i t))
      (y (j (cat (packetPick97 hp i t)))) (z (j (cat i))) ∈ coreSpace x y z f d h E := by
  intro i t
  have hg := packet_plain_all97 x y z f d h E hh j u F hq hm hsum cat hp
      howner hfull hu hcluster hsame horder i t
  unfold output at hg
  by_cases hi : i < packetPick97 hp i t
  · rw [if_pos (horder hi)] at hg
    have hcol := hink (chosenToken131 hp i t)
    rw [chosenToken_left_index hp i t hi] at hcol
    rwa [hcol] at hg
  · have hj := le_of_not_gt hi
    rw [if_neg (not_lt_of_ge (horder.monotone hj))] at hg
    have hcol := hink (chosenToken131 hp i t)
    rw [chosenToken_right_index hp i t hj] at hcol
    rwa [hcol] at hg

#print axioms earliest_iff_chooses131
#print axioms chosenToken_left_index
#print axioms chosenToken_right_index
#print axioms colored_plain_genuine
end
end RectangularH3.Packet
