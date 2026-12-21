import ThirdG9ActualG2PhysicalRows0245

namespace RectangularH3.ThirdG9

/-- Step B's two singleton receivers per pair-bin; when the old
singleton count u is odd, index u is the special receiver at the
right end of the final pair. This definition does not renumber marks
inside either receiver. -/
def g9PairBinReceiver0331 (n : ℕ) (i : Fin n) (side : Bool) : Fin (2*n) :=
  ⟨2*i.val + if side then 1 else 0, by
    have hi := i.isLt
    cases side <;> simp <;> omega⟩

theorem g9_pair_bin_receivers_injective0331 (n : ℕ) :
    Function.Injective (fun p : Fin n × Bool => g9PairBinReceiver0331 n p.1 p.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hh := congrArg Fin.val h
  change 2*i.val + (if s then 1 else 0) = 2*j.val + (if t then 1 else 0) at hh
  cases s <;> cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at hh
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

theorem g9_odd_singleton_special_is_last0331 (n u : ℕ) (hu : u + 1 = 2*n)
    (hn : 0<n) :
    (g9PairBinReceiver0331 n ⟨n-1,by omega⟩ false).val = u-1 ∧
      (g9PairBinReceiver0331 n ⟨n-1,by omega⟩ true).val = u := by
  change 2*(n-1)+0 = u-1 ∧ 2*(n-1)+1 = u
  omega

/-- The reserved donor comes from the next bin, with wraparound. It is
never an ordinary donor wholly contained in this receiving bin. The
odd-u special receiver is paired at the last bin and gets the
untrimmed reserved donor from bin zero. -/
def g9PairBinNext0331 {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by
    have hi := i.isLt
    omega⟩

theorem g9_pair_bridge_bin_ne0331 {n : ℕ} (hn : 2≤n) (i : Fin n) :
    g9PairBinNext0331 i ≠ i := by
  intro he
  have hh := congrArg Fin.val he
  unfold g9PairBinNext0331 at hh
  split at hh
  · change i.val+1=i.val at hh
    omega
  · rename_i h
    change 0=i.val at hh
    omega

theorem g9_last_bin_receives_first_reserved0331 {n : ℕ} (hn : 2≤n) :
    g9PairBinNext0331 (⟨n-1,by omega⟩ : Fin n) = (⟨0,by omega⟩ : Fin n) := by
  have h : ¬ n-1+1<n := by omega
  unfold g9PairBinNext0331
  rw [dif_neg h]

#print axioms g9_pair_bin_receivers_injective0331
#print axioms g9_odd_singleton_special_is_last0331
#print axioms g9_pair_bridge_bin_ne0331
#print axioms g9_last_bin_receives_first_reserved0331
end RectangularH3.ThirdG9
