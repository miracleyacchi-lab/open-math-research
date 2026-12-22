import OuterOddT4ShapePairs0812
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

private theorem lo_sum0711 (h : ℕ) : (∑ i : Fin h,Y h ((cls0_0711 h i).val))=h := by
  unfold Y
  have hval (i:Fin h) : ((cls0_0711 h i).val).val=i.val := rfl
  simp only [hval,Fin.isLt,if_true]
  by_cases hp : h%2=0
  · simp only [hp,if_true]
    obtain ⟨k,hk⟩ : ∃ k,h=2*k := ⟨h/2,by omega⟩
    subst h
    exact even_sum0711 k
  · simp [hp]

private theorem hi_sum0711 (h : ℕ) : (∑ i : Fin (h+1),Y h ((cls1_0711 h i).val))=2*(h+1) := by
  unfold Y
  have hval (i:Fin (h+1)) : ((cls1_0711 h i).val).val=h+i.val := rfl
  simp only [hval,show ∀ i:Fin (h+1), ¬h+i.val<h from fun _=>by omega,if_false,Nat.add_sub_cancel_left]
  by_cases hp : h%2=0
  · simp [hp,Nat.mul_comm]
  · simp only [hp,if_false]
    obtain ⟨k,hk⟩ : ∃ k,h+1=2*k := ⟨(h+1)/2,by omega⟩
    have hx : (∑ i : Fin (h+1), ((if i.val%2=0 then (1:ℕ) else 3)+(if i.val%2=0 then 2 else 0)))=3*(h+1) := by
      simp only [show ∀ i : Fin (h+1), (if i.val%2=0 then (1:ℕ) else 3)+(if i.val%2=0 then 2 else 0)=3 from fun i=>by split_ifs <;> omega]
      simp [Nat.mul_comm]
    rw [Finset.sum_add_distrib] at hx
    have he : (∑ i : Fin (h+1), if i.val%2=0 then (2:ℕ) else 0)=h+1 := by
      rw [hk]; exact even_sum0711 k
    omega

private theorem sumY0711 (h : ℕ) : (∑ i : Fin (A h), Y h i)=3*h+2 := by
  let f : Fin (h+(h+1)) → ℕ := fun i => Y h ⟨i.val,by unfold A; have := i.isLt; omega⟩
  have hEq : (∑ i : Fin (h+(h+1)),f i)=(∑ i : Fin (A h),Y h i) :=
    Fintype.sum_equiv (finCongr (by unfold A; omega)) f (Y h) (fun _=>rfl)
  rw [Fin.sum_univ_add] at hEq
  change (∑ i : Fin h,Y h ((cls0_0711 h i).val))+
    (∑ i : Fin (h+1),Y h ((cls1_0711 h i).val))=_ at hEq
  rw [lo_sum0711,hi_sum0711] at hEq
  omega

theorem shape_generic0711 {h : ℕ} (hh : 12≤h) : Shape h := by
  refine ⟨?_,pair0711 hh,prev0711 hh,sumY0711 h,?_⟩
  · intro i; unfold Y; split_ifs <;> omega
  · intro j
    fin_cases j
    · constructor
      · exact (Fintype.card_congr (cls0_0711 h)).symm.trans (by simp [n])
      · simpa using (Fintype.sum_equiv (cls0_0711 h) (fun i=>Y h ((cls0_0711 h i).val)) (fun i=>Y h i.val) (fun _=>rfl)).symm.trans (lo_sum0711 h)
    · constructor
      · exact (Fintype.card_congr (cls1_0711 h)).symm.trans (by simp [n])
      · simpa using (Fintype.sum_equiv (cls1_0711 h) (fun i=>Y h ((cls1_0711 h i).val)) (fun i=>Y h i.val) (fun _=>rfl)).symm.trans (hi_sum0711 h)

noncomputable def classEquiv_generic0711 (h:ℕ) (hh:12≤h) (j:Fin 2) :
    Fin (n h j) ≃ {i : Fin (A h) // D h i=j} :=
  (Fintype.equivFinOfCardEq ((shape_generic0711 hh).2.2.2.2 j).1).symm

#print axioms shape_generic0711
end RectangularH3.EarlyTransport46.OuterOddT4
