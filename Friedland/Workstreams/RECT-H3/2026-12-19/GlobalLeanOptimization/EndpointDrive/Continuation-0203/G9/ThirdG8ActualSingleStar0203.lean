import ThirdG8RankDP0027
import Mathlib.Tactic.NormNum

namespace RectangularH3.ThirdG9

/-- A prefix of ordinary original radial labels adds one per label
when the actual effective form rank is positive. -/
theorem g8_actual_radial_prefix0203 (n r : ℕ) (s : List Bool) :
    g8RankDP0027 (List.replicate n false ++ s) r =
      g8RankDP0027 s r + if r=0 then 0 else n := by
  induction n with
  | zero => by_cases h : r=0 <;> simp [h]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,g8RankDP0027,ih]
    by_cases h : r=0 <;> simp [h,Nat.add_assoc]

theorem g8_actual_radial_tail0203 (n r : ℕ) :
    g8RankDP0027 (List.replicate n false) r = if r=0 then 0 else n := by
  simpa [g8RankDP0027] using g8_actual_radial_prefix0203 n r []

/-- One actual original selected star of bidegree (d,d) after n
earlier radial labels. At rank two all three live-rank costs are
compared, rather than charging a fictitious fourth bridge condition. -/
theorem g8_actual_one_star_rank_two0203 (n d : ℕ) :
    g8RankDP0027 (List.replicate n false ++ true::List.replicate d false) 2 =
      n + min (4+d) (1+2*d) := by
  rw [g8_actual_radial_prefix0203,if_neg (by decide : (2:ℕ)≠0)]
  simp only [g8RankDP0027,g8_actual_radial_tail0203,List.length_replicate]
  norm_num
  omega

/-- A single selected partial star reaches its *actual* edge budget
once r exceeds its tail degree, even when the entire donor block is
much larger than r. This is the special-source one-star shape, not a
complete block approximation. -/
theorem g8_actual_one_star_flat0203 (n d r : ℕ) (hr : 3≤r) (hd : d+1≤r) :
    g8RankDP0027 (List.replicate n false ++ true::List.replicate d false) r =
      n+1+d+2*d := by
  rw [g8_actual_radial_prefix0203,if_neg (by omega : r≠0)]
  obtain ⟨k,rfl⟩ : ∃ k, r=k+3 := ⟨r-3,by omega⟩
  let l := List.replicate d false
  have heq : g8RankDP0027 (true::l) ((k+1)+2) =
      min (g8RankDP0027 l ((k+1)+2)+2*((k+1)+2))
        (min (g8RankDP0027 l ((k+1)+1)+((k+1)+2)+l.length)
          (g8RankDP0027 l (k+1)+1+2*l.length)) := by
    simp only [g8RankDP0027]
  change g8RankDP0027 (true::l) ((k+1)+2)+n = _
  rw [heq]
  dsimp only [l]
  simp only [g8_actual_radial_tail0203,List.length_replicate,
    show (k+1)+2≠0 by omega,show (k+1)+1≠0 by omega,show k+1≠0 by omega,if_false]
  omega

#print axioms g8_actual_radial_prefix0203
#print axioms g8_actual_one_star_rank_two0203
#print axioms g8_actual_one_star_flat0203
end RectangularH3.ThirdG9
