import Mathlib.Tactic.NormNum.Prime
import Fold
namespace Friedland.Word
open scoped BigOperators

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem prime : Nat.Prime 8191 := by norm_num
local instance primeFact : Fact (Nat.Prime 8191) := ⟨prime⟩

variable {n : ℕ}
def dot (v : Fin n → K) (x : ℕ) := ∑ i, (digit x i.val:K)*v i
def Ok (v : Fin n → K) (x : ℕ) :=
  dot v x=0 ∧ ∀ i, i<n → digit x i<24576

theorem dot_ax (v : Fin n → K) (x y a : ℕ)
    (h : ∀ i, i<n → digit x i+a*digit y i<B) :
    dot v (x+a*y)=dot v x+(a:K)*dot v y := by
  unfold dot
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [digit_ax _ _ _ n h _ i.isLt,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]

theorem fold_ok (v : Fin n → K) (x : ℕ) (h : dot v x=0) : Ok v (fold n x) := by
  refine ⟨?_,fold_lt _ _⟩
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (fun a : ℕ => (a:K)) (fold_mod n x i i.isLt)
  simp only [ZMod.natCast_mod] at e
  rw [e]

theorem ok_zero (v : Fin n → K) : Ok v 0 := by
  simp [Ok,dot,digit_zero_word]

theorem ok_pick (v : Fin n → K) (xs : List ℕ) (hs : ∀ x∈xs,Ok v x) (k : ℕ) :
    Ok v (pick xs k) := by
  induction xs generalizing k with
  | nil => exact ok_zero v
  | cons a xs ih =>
    cases k with
    | zero => exact hs _ (List.mem_cons_self ..)
    | succ k => exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) k

theorem ok_comb (v : Fin n → K) (xs : List ℕ) (hs : ∀ x∈xs,Ok v x)
    (l w : ℕ) (hl : l≤512) :
    dot v (comb xs l w)=0 ∧ ∀ i,i<n → digit (comb xs l w) i ≤ 201326592*l := by
  induction l generalizing w with
  | zero => simp [comb,dot,digit_zero_word]
  | succ l ih =>
    obtain ⟨hx,bx⟩ := ih (w/4194304) (by omega)
    obtain ⟨hy,by'⟩ := ok_pick v xs hs (w/8192%512)
    have bound (i : ℕ) (hi : i<n) :
        digit (comb xs l (w/4194304)) i +
          w%8192*digit (pick xs (w/8192%512)) i ≤ 201326592*(l+1) := by
      have b1:=bx i hi
      have b2:=Nat.mul_le_mul (Nat.mod_lt w (by decide : 0<8192)).le (by' i hi).le
      omega
    have h := fun i hi => lt_of_le_of_lt (bound i hi) (by change _ < 549755813888;omega : 201326592*(l+1)<B)
    rw [comb,dot_ax v _ _ _ h,hx,hy,mul_zero,add_zero]
    refine ⟨rfl,fun i hi => ?_⟩
    rw [digit_ax _ _ _ _ h _ hi]
    exact bound i hi

theorem next_ok (v : Fin n → K) (xs : List ℕ) (hs : ∀ x∈xs,Ok v x)
    (x l w : ℕ) (hx : Ok v x) (hl : l≤512) :
    Ok v (fold n (x+comb xs l w)) := by
  obtain ⟨hc,bc⟩ := ok_comb v xs hs l w hl
  have e := dot_ax v x (comb xs l w) 1 (by
    intro i hi
    have he := hx.2 i hi
    have hf := bc i hi
    change _ < 549755813888
    omega)
  apply fold_ok
  simpa only [one_mul,hx.1,hc,mul_zero,add_zero] using e

theorem run_sound (row : ℕ → ℕ) (v : Fin n → K) (hr : ∀ i,Ok v (row i))
    (steps : List Step) (xs : List ℕ) (m : ℕ) (hs : ∀ x∈xs,Ok v x)
    (hc : run n row steps xs m=true) :
    ∀ i : Fin n,digit m i.val ≠ B-1 → v i=0 := by
  induction steps generalizing xs m with
  | nil =>
    have he : m = full n := eq_of_beq hc
    exact fun i hi => (hi (he ▸ dfull n i i.isLt)).elim
  | cons s ss ih =>
    let x := fold n (row s.idx + comb xs s.len s.code)
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨hj,hl⟩,hz⟩,hp⟩,ht⟩ := hc
    have ho : Ok v x := next_ok v xs hs _ _ _ (hr s.idx) hl
    have hr' := ih (x::xs) (m ||| mark s.col) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact ho
      · exact hs y hm) ht
    let j : Fin n := ⟨s.col,hj⟩
    have other (k : Fin n) (hk : k≠j) (hm : digit m k.val ≠ B-1) : v k=0 := by
      apply hr'
      rw [digit_or,digit_mark s.col _ (fun h => hk (Fin.ext h)),Nat.or_zero]
      exact hm
    have he : (digit x j.val:K)*v j=0 := by
      have e := ho.1
      unfold dot at e
      rw [Finset.sum_eq_single j] at e
      · exact e
      · intro k _ hk
        by_cases h : digit m k.val = B-1
        · have eq := zeros_sound (x:=x &&& m) hz k k.isLt
          rw [digit_and,h,full_and] at eq
          have h0 : (digit x k.val:K)=0 := by
            rw [← ZMod.natCast_mod,eq,Nat.cast_zero]
          rw [h0,zero_mul]
        · rw [other k hk h,mul_zero]
      · simp
    have hn : (digit x j.val:K)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact hp
    intro i hi
    by_cases h : i=j
    · exact h.symm ▸ (mul_eq_zero.mp he).resolve_left hn
    · exact other i h hi

theorem cleared (row : ℕ → ℕ) (v : Fin n → K) (hr : ∀ i,Ok v (row i))
    (steps : List Step) (hc : run n row steps [] 0=true) : v=0 := by
  funext i
  exact run_sound row v hr steps [] 0 (by simp) hc i (by rw [digit_zero_word];decide)
end Friedland.Word
