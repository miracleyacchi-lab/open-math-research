import CenteredSeparated

namespace RectangularH3.Centered.FloorRoster
open Packet
noncomputable section
variable {a b c m : ℕ}

theorem uniform_size (ha : 0<a) (i : Fin a) : size (a*m) i = m := by
  have h (j : ℕ) : offset a (a*m) j = j*m := by
    unfold offset
    rw [show j*(a*m) = (j*m)*a by ac_rfl, Nat.mul_div_cancel _ ha]
  unfold size
  rw [h,h,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]

def uniformPlan (ha : 4 ≤ a) (hm : 0<m) (hb : m < b) (hw : b ≤ 2*m) :
    Plan a b (a*m) where
  ha := by omega
  hr := Nat.mul_pos (by omega) hm
  next := succ
  primary := fun i => succ (succ i)
  secondary := fun i => succ (succ (succ i))
  tail := fun _ => 0
  diff := fun _ => 2*m-b
  mask := fun _ => 0
  tailFits := fun _ => Nat.zero_le _
  debt := by intro i; simp only [uniform_size (by omega : 0<a)]; omega
  protectedCore := by intro i; simp only [uniform_size (by omega : 0<a),Nat.sub_zero]; omega
  protectedTail := fun _ => Nat.zero_le _
  width := by intro i j; simp only [uniform_size (by omega : 0<a)]; omega
  sizeFits := by intro i; rw [uniform_size (by omega : 0<a)]; omega

theorem rawWeight_const (color k d v : ℕ) :
    rawWeight (fun _ => color) k d color v = 1+d := by
  have h (j : ℕ) : rawColor (fun _ => color) k v j = color := by
    unfold rawColor
    split <;> simp
  simp [rawWeight,h]

theorem uniform_grid (ha : 4 ≤ a) (hm : 0<m) (hb : m < b) (hw : b ≤ 2*m)
    (he : 4*m ≤ c) (hd : 2*m-b < b-m)
    (hbudget : (c-2*m)*(b-m) - (a*m-2*m) ≤ m*(2*m-b)) :
    GridSpan a b c (a*m) := by
  let D := uniformPlan ha hm hb hw
  have hn : D.next = succ := rfl
  have hsz : ∀ i : Fin a, size (a*m) i = m := uniform_size (by omega)
  have hc (g : Fin a) : size (a*m) g + size (a*m) (reverse g ⟨0, by omega⟩) ≤ c := by
    rw [hsz,hsz]; omega
  have he' (g) : (D.cyclicBanks ha hn hc g).e = c-2*m := by
    change c - (size (a*m) g + size (a*m) (reverse g ⟨0,by omega⟩)) = _
    rw [hsz,hsz]; omega
  have hk (g) : (D.cyclicBanks ha hn hc g).k = b-m := by
    change b-size (a*m) g = _; rw [hsz]
  have hlen (g j) : size (a*m) (reverse g j) ≤ (D.cyclicBanks ha hn hc g).e := by
    rw [hsz,he']; omega
  refine D.grid_of_separated_numerical ha hn hc (fun g => hlen g _) (fun g => hlen g _) ?_ ?_ ?_
  · intro g; rw [hsz,hsz,he']; omega
  · intro g; rw [hk]; exact ⟨hd,hd⟩
  · intro g
    rw [he',hk,hsz,hsz]
    have hp (v : Fin (size (a*m) (reverse g ⟨1,by omega⟩))) :
        (D.cyclicPairs ha hn hc (fun g => hlen g _) (fun g => hlen g _) g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1 = 2*m-b := by
      have hh : succ (succ (reverse g ⟨1,by omega⟩)) = g :=
        (congrArg succ (reverse_step g ⟨0,by omega⟩ ⟨1,by omega⟩ rfl)).trans
          (reverse_head g ⟨0,by omega⟩ rfl)
      have hp' : D.paint (reverse g ⟨1,by omega⟩) = (fun _ => g.val) := by
        funext j
        change (if (0 : ℕ).testBit j then _ else (succ (succ (reverse g ⟨1,by omega⟩))).val) = _
        simp [hh]
      rw [hp']
      change rawWeight (fun _ => g.val) _ (2*m-b) g.val _ - 1 = _
      rw [rawWeight_const]
      omega
    have hsum : (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc (fun g => hlen g _) (fun g => hlen g _) g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1)) =
          (Finset.sum (Finset.univ : Finset (Fin (size (a*m) (reverse g ⟨1,by omega⟩)))) (fun _ => 2*m-b)) :=
      Finset.sum_congr rfl (fun v _ => hp v)
    rw [hsum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsz]
    have hh : (c-2*m)*(b-m) - (a*m-m-m) ≤ m*(2*m-b) := by
      rw [Nat.sub_sub, ← Nat.two_mul]
      exact hbudget
    exact hh.trans (Nat.le_add_right _ _)

#print axioms uniform_grid
end
end RectangularH3.Centered.FloorRoster
