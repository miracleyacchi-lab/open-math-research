import Gate873
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange YearEnd
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 165000
variable {a b c s l e : ℕ}

def smallTables889 : Prop :=
  (∀ l:ℕ,94≤l → l<107 → Mini.Exact.page l=true) ∧
  (∀ s l:ℕ,9≤s → s≤11 → 94≤l → l<Mini.Flight.first s → Mini.Pool.page s l=true)

theorem classify889 (book:smallTables889)
    (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (hard:CurrentP71.hard a b c (expected a b c))
    (box:box865 a b c) (top:c=smallRankHigh0225 a b (expected a b c))
    (bad:¬GridSpan a b c (expected a b c))
    (ll:L a b=l) (ee:deficit a b c=e) (ss:(e+72)/l=s) :
    8≤s ∧ s≤11 ∧ 94≤l ∧ l<Mini.Flight.first s ∧ (a,b,c)∈Mini.Pool.left s l := by
  obtain ⟨eq,live,gate,spare⟩:=unpaid873 st ha edge hard box top bad ll ee
  obtain ⟨_,_,_,_,_,big,limit,short⟩:=box
  have ab:=st.ordered₁
  have z:l+2=a+b:=by unfold L at ll;omega
  have lp:94≤l:=by omega
  have pos:0<l:=by omega
  unfold strip865 at short
  rw [ll,ee,ss] at short
  have hs:8≤s:=by rw [←ss];exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have ht:s<12:=by rw [←ss];exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have low:s*l≤e+72:=by rw [←ss];exact Nat.div_mul_le_self _ _
  have high:e+72<(s+1)*l:=by rw [←ss];exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  refine ⟨hs,by omega,lp,short,?_⟩
  by_cases h:s=8
  · rw [h] at short low high ⊢
    change l<107 at short
    have p:=book.1 l lp short
    unfold Mini.Exact.page at p
    have u:=List.all_eq_true.mp p (a-48) (List.mem_range.mpr (by omega))
    simp only [Nat.add_sub_of_le ha,show l+2-a=b by omega,Bool.or_eq_true,decide_eq_true_eq] at u
    have v:=u.resolve_left (not_lt.mpr ab)
    have k:=List.all_eq_true.mp v (e-(8*l+1)) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (by omega:8*l+1≤e)] at k
    simp only [Mini.Exact.item,Bool.or_eq_true,decide_eq_true_eq] at k
    have y:=k.resolve_right (gate 8)
    have d:(a,b,c)∈Mini.Exact.five:=by rw [eq];tauto
    simp only [Mini.Exact.five,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
    rcases d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rw [←ll] <;> decide +kernel
  have p:=book.2 s l (by omega) (by omega) lp short
  unfold Mini.Pool.page at p
  have u:=List.all_eq_true.mp p (a-48) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le ha,show l+2-a=b by omega] at u
  have k:=List.all_eq_true.mp u (e-(s*l-72)) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (by omega:s*l-72≤e)] at k
  simp only [Mini.Pool.live,Bool.or_eq_true,decide_eq_true_eq] at k
  rw [eq]
  exact k.resolve_left (not_or.mpr ⟨live,gate s⟩)
#print axioms classify889
end RectangularH3.Upper.Ridge.Fine
