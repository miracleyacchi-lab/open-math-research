import U2CutPair
namespace RectangularH3.U2Jan.Relay.Plan
open Finset Compact
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 29000
set_option Elab.async false
variable {a b d k m : ℕ} (u : Relay.Plan a)

theorem cost {n : ℕ} (n2 : 2≤n) (cap : 3*d+2≤m) (loss : k+d≤m+2) :
    (3*(n-1)+1)*d+k ≤ n*m := by
  have z := Nat.mul_le_mul_left (n-1) cap
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 3] at z
  rw [Nat.add_mul,one_mul]
  have eq : (n-1)*m+m=n*m := by rw [←Nat.succ_mul,show (n-1).succ=n by omega]
  omega

theorem large_set (g i : Fin a) (T : Finset (Fin a)) (off : g∉T) (more : 2≤T.card)
    (hd : ∀j,u.h j≤d) (hm : ∀j,m≤u.M j) (cap : 3*d+2≤m) (loss : k+d≤m+2) :
    (u.internal (insert g T)).card + (if i∈T then k else 0) ≤ ∑ j∈T,u.M j := by
  have ins := card_insert_of_notMem off
  have hits' := small_graph u.lo u.hi (insert g T) (by omega)
  have upper : hits a (insert g T)≤3*(T.card-1)+1 := by split at hits' <;> omega
  have low : T.card*m ≤ ∑ j∈T,u.M j := by
    simpa using (sum_le_sum (s:=T) (f:=fun _ => m) (g:=u.M) (fun j _ => hm j))
  exact (Nat.add_le_add ((u.internal_le _ hd).trans (Nat.mul_le_mul_right d upper))
    (show (if i∈T then k else 0)≤k by split <;>omega)).trans ((cost more cap loss).trans low)

/-- In the entire low range the only extra Hall tests involve
    a pair of mutually directed groups. -/
def opposite (b : ℕ) (g : Fin a) : Prop :=
  ∀ j, arc g j → arc j g → b+(u.internal {g,j}).card ≤ u.M g+u.M j

theorem anchor (g : Fin a) (rev : u.opposite b g)
    (part : ∀ l, 0<u.v l ∧ u.v l<u.h l)
    (wide : ∀ l, b+u.h l=u.M l+u.M (next59 l))
    (size : ∀ p q, u.M p≤u.M q+1)
    (bd : u.M g≤b) (hd : ∀j,u.h j≤d) (hm : ∀j,m≤u.M j)
    (cap : 3*d+2≤m) (loss : b-u.M g+d≤m+2) :
    u.Anchor g (b-u.M g) := by
  apply u.combine
  intro i
  by_cases eq : i=g
  · subst i;exact u.self_cell g
  apply u.cell_of_cuts g i eq
  intro T off
  rcases T.eq_empty_or_nonempty with h|h
  · subst T;simp [u.one]
  by_cases s : T.card=1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp s
    have lp : b+(u.internal {g,j}).card ≤ u.M g+u.M j := by
      by_cases bi : arc g j ∧ arc j g
      · exact rev _ bi.1 bi.2
      exact u.pair_direct g j bi part wide size
    rw [sum_singleton]
    split <;> omega
  exact u.large_set g i T off (by have := card_pos.mpr h;omega) hd hm cap loss

#print axioms large_set
#print axioms anchor
end
end RectangularH3.U2Jan.Relay.Plan
