import Extract889
import Pack890_8
import Pack890_9
import Pack890_10
import Pack890_11
import Close893
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 160000
variable {a b c:ℕ}
theorem missing894 (book:smallTables889) (st:Strict a b c)
    (top:c=smallRankHigh0225 a b (expected a b c)) (edge:L a b+5≤c)
    (gap:3*b<deficit a b c) (ha:48≤a)
    (nh:¬PaperPencil.highAllNatGate0218 a b c (expected a b c))
    (hard:CurrentP71.hard a b c (expected a b c))
    (bad:¬GridSpan a b c (expected a b c)) : (a,b,c)∈left893 := by
  have big:8*L a b<deficit a b c:=by
    by_contra! small
    exact bad (official731 (fun _ _ _=>True) st ⟨⟨trivial,small⟩,top⟩ edge gap ha nh hard)
  have box:=bound865 st ha edge big bad
  let s := (deficit a b c+72)/L a b
  obtain ⟨hs,ht,lp,lt,mem⟩:=classify889 (s:=s) book st ha edge hard box top bad rfl rfl rfl
  apply trim893 hs ht lp box.1 bad
  have h:s=8 ∨ s=9 ∨ s=10 ∨ s=11:=by omega
  rcases h with h|h|h|h
  · rw [h] at lt mem ⊢
    exact (pack8 _ lp lt _ mem).resolve_right bad
  · rw [h] at lt mem ⊢
    exact (pack9 _ lp lt _ mem).resolve_right bad
  · rw [h] at lt mem ⊢
    exact (pack10 _ lp lt _ mem).resolve_right bad
  · rw [h] at lt mem ⊢
    exact (pack11 _ lp lt _ mem).resolve_right bad
#print axioms missing894
end RectangularH3.Upper.Ridge
