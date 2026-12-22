import OddSevenGroupedT3Shape0450

namespace RectangularH3.EarlyTransport46.OddSevenGroupedT30450
open scoped BigOperators Nat
open RectangularH3.Backwards107

private theorem slot0 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 0+T 0-1)/T 0))≤
      2*(9*n+s)+1-M n s 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+6-1)/6)+(2*((n*0+s*0+0+6-1)/6)+(3*((n*5+s*1+2+6-1)/6)))≤2*(9*n+s)+1-(9*n+s+2)
  omega

private theorem slot1 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 1+T 1-1)/T 1))≤
      2*(9*n+s)+1-M n s 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+6-1)/6)+(2*((n*6+s*1+0+6-1)/6)+(3*((n*2+s*1+1+6-1)/6)))≤2*(9*n+s)+1-(9*n+s+1)
  omega

private theorem slot2 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 2+T 2-1)/T 2))≤
      2*(9*n+s)+1-M n s 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*14+s*3+5+8-1)/8)))≤2*(9*n+s)+1-(9*n+s+0)
  omega

private theorem slot3 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 3+T 3-1)/T 3))≤
      2*(9*n+s)+1-M n s 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+7-1)/7)+(2*((n*0+s*0+0+7-1)/7)+(3*((n*10+s*0+0+7-1)/7)))≤2*(9*n+s)+1-(9*n+s+2)
  omega

private theorem slot4 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 4+T 4-1)/T 4))≤
      2*(9*n+s)+1-M n s 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+6-1)/6)+(2*((n*0+s*0+0+6-1)/6)+(3*((n*5+s*0+0+6-1)/6)))≤2*(9*n+s)+1-(9*n+s+1)
  omega

private theorem slot5 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 5+T 5-1)/T 5))≤
      2*(9*n+s)+1-M n s 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*9+s*1+1+6-1)/6)+(2*((n*2+s*0+0+6-1)/6)+(3*((n*4+s*0+0+6-1)/6)))≤2*(9*n+s)+1-(9*n+s+2)
  omega

private theorem slot6 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 6+T 6-1)/T 6))≤
      2*(9*n+s)+1-M n s 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+6-1)/6)+(2*((n*1+s*0+0+6-1)/6)+(3*((n*5+s*0+0+6-1)/6)))≤2*(9*n+s)+1-(9*n+s+1)
  omega

private theorem delivery0 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 0)*T 0≤7*(9*n+s)+9-M n s 0-
      M n s ((finRotate 7).symm 0)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+2))*6≤
    7*(9*n+s)+9-(9*n+s+2)-(9*n+s+1)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*5+s*1+2))))
  omega

private theorem delivery1 (n s : ℕ) (_hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 1)*T 1≤7*(9*n+s)+9-M n s 1-
      M n s ((finRotate 7).symm 1)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+1))*6≤
    7*(9*n+s)+9-(9*n+s+1)-(9*n+s+2)+(0*(n*0+s*0+0)+(1*(n*6+s*1+0)+(2*(n*2+s*1+1))))
  omega

private theorem delivery2 (n s : ℕ) (_hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 2)*T 2≤7*(9*n+s)+9-M n s 2-
      M n s ((finRotate 7).symm 2)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+0))*8≤
    7*(9*n+s)+9-(9*n+s+0)-(9*n+s+1)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*14+s*3+5))))
  omega

private theorem delivery3 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 3)*T 3≤7*(9*n+s)+9-M n s 3-
      M n s ((finRotate 7).symm 3)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+2))*7≤
    7*(9*n+s)+9-(9*n+s+2)-(9*n+s+0)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*10+s*0+0))))
  omega

private theorem delivery4 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 4)*T 4≤7*(9*n+s)+9-M n s 4-
      M n s ((finRotate 7).symm 4)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+1))*6≤
    7*(9*n+s)+9-(9*n+s+1)-(9*n+s+2)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*5+s*0+0))))
  omega

private theorem delivery5 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 5)*T 5≤7*(9*n+s)+9-M n s 5-
      M n s ((finRotate 7).symm 5)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+2))*6≤
    7*(9*n+s)+9-(9*n+s+2)-(9*n+s+1)+(0*(n*9+s*1+1)+(1*(n*2+s*0+0)+(2*(n*4+s*0+0))))
  omega

private theorem delivery6 (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    (2*(9*n+s)+1-M n s 6)*T 6≤7*(9*n+s)+9-M n s 6-
      M n s ((finRotate 7).symm 6)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(9*n+s)+1-(9*n+s+1))*6≤
    7*(9*n+s)+9-(9*n+s+1)-(9*n+s+2)+(0*(n*0+s*0+0)+(1*(n*1+s*0+0)+(2*(n*5+s*0+0))))
  omega

theorem slot (n s : ℕ) (hn : 3≤n) (hs : s<9) (g : Fin 7) :
    let t := 2*(9*n+s)+9-(M n s g+M n s ((finRotate 7).symm g))
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j g+t-1)/t))≤
      2*(9*n+s)+1-M n s g := by
  dsimp only
  rw [t_exact]
  fin_cases g
  · exact slot0 n s hn hs
  · exact slot1 n s hn hs
  · exact slot2 n s hn hs
  · exact slot3 n s hn hs
  · exact slot4 n s hn hs
  · exact slot5 n s hn hs
  · exact slot6 n s hn hs

theorem delivery_nat (n s : ℕ) (hn : 3≤n) (hs : s<9) (g : Fin 7) :
    (2*(9*n+s)+1-M n s g)*T g≤7*(9*n+s)+9-M n s g-
      M n s ((finRotate 7).symm g)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j g := by
  fin_cases g
  · exact delivery0 n s hn hs
  · exact delivery1 n s hn hs
  · exact delivery2 n s hn hs
  · exact delivery3 n s hn hs
  · exact delivery4 n s hn hs
  · exact delivery5 n s hn hs
  · exact delivery6 n s hn hs

theorem delivery (n s : ℕ) (hn : 3≤n) (hs : s<9) (g : Fin 7) :
    let t := 2*(9*n+s)+9-(M n s g+M n s ((finRotate 7).symm g))
    ((((2*(9*n+s)+1-M n s g)*t : ℕ):ℤ)-
      ((7*(9*n+s)+9-M n s g-M n s ((finRotate 7).symm g):ℕ):ℤ))≤
        ∑ j : Fin 3,(j.val*groupedQuota0411 d (A n s) j g : ℕ) := by
  dsimp only
  rw [t_exact]
  have h := delivery_nat n s hn hs g
  have hi := Int.ofNat_le.mpr h
  simp only [Nat.cast_add] at hi
  omega

theorem grouped_budget (n s : ℕ) (hn : 3≤n) (hs : s<9) :
    GroupedBudget0411 (2*(9*n+s)+1) (2*(9*n+s)+9) (7*(9*n+s)+9)
      (M n s) d (A n s) :=
  ⟨total n s,row n s,chunks hn,legal n s,owner_bound hn,room n s,full n s,
    class_exact hn,actual_size n s,slot n s hn hs,delivery n s hn hs⟩

#print axioms grouped_budget
end RectangularH3.EarlyTransport46.OddSevenGroupedT30450
