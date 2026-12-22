import PureNumericRoster1858
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem odd_tail_9_17_25_no_roster_2159 : ¬ Nonempty (PureNumericRoster1858 9 17 25 79) := by
  classical
  rintro ⟨p⟩
  let w (i : Fin 9) := p.w (p.d i)
  let M := p.M
  let s := finRotate 9
  have hR : (∑ i,M i)=79 := p.hR
  have hrot : (∑ i : Fin 9,M (s i))=79 :=
    (Fintype.sum_equiv s _ _ (fun _=>rfl)).trans hR
  have hp (i : Fin 9) : M i+M (s i)=17+w i := by
    have hh : 17≤M i+M (s i) := by
      simpa only [M,s,Equiv.symm_apply_apply,Nat.add_comm] using p.full (s i)
    have hw : w i=M i+M (s i)-17 := p.weights i
    omega
  have hW : (∑ i,w i)=5 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hp i)
    simp only [Finset.sum_add_distrib,hR,hrot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    omega
  have hclass (j : Fin p.k) (f : Fin 9 → ℕ) :
      (∑ u, f (p.cls j u).val) ≤ ∑ i, f i := by
    calc
      _ = ∑ i : {i : Fin 9 // p.d i=j}, f i.val := Fintype.sum_equiv (p.cls j) _ _ (fun _=>rfl)
      _ ≤ _ := by
        rw [← Finset.subtype_univ (fun i : Fin 9 => p.d i=j),Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
        exact Finset.sum_le_sum (fun i _=>by split_ifs <;> omega)
  have hwidth (j : Fin p.k) : p.w j≤1 := by
    have hb := hclass j w
    have hc : (∑ u : Fin (p.n j),w (p.cls j u).val)=p.n j*p.w j := by
      calc
        _ = ∑ _u : Fin (p.n j),p.w j := by
          apply Finset.sum_congr rfl
          intro u _
          change p.w (p.d (p.cls j u).val)=p.w j
          rw [(p.cls j u).property]
        _ = _ := by simp
    rw [hc,hW] at hb
    have hn := p.hn j
    by_contra! hbad
    have ht := Nat.mul_le_mul hn (show 2≤p.w j by omega)
    omega
  obtain ⟨j,hj⟩ : ∃ j,p.w j=1 := by
    by_contra! hz
    have h0 (i : Fin 9) : w i=0 := by
      have ha := hwidth (p.d i)
      have hb := hz (p.d i)
      change p.w (p.d i)=0
      omega
    simp [h0] at hW
  have hsq (i : Fin 9) : (w i:ℤ)*((M i:ℤ)-M (s i))=
      ((M i:ℤ)^2-17*(M i:ℤ))-((M (s i):ℤ)^2-17*(M (s i):ℤ)) := by
    have hz : (M i:ℤ)+M (s i)=17+(w i:ℤ) := by exact_mod_cast hp i
    have hh := congrArg (fun q:ℤ => q*((M i:ℤ)-M (s i))) hz
    nlinarith only [hh]
  have hWeighted : (∑ i, (w i*M i)) = ∑ i, (w i*M (s i)) := by
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hsq i)
    simp only [mul_sub,Finset.sum_sub_distrib] at hs
    have hr : (∑ i : Fin 9, ((M (s i):ℤ)^2-17*(M (s i):ℤ)))=∑ i : Fin 9, ((M i:ℤ)^2-17*(M i:ℤ)) :=
      Fintype.sum_equiv s _ _ (fun _=>rfl)
    simp only [Finset.sum_sub_distrib] at hr
    rw [hr,sub_self] at hs
    have hz : ((∑ i, (w i*M i) : ℕ):ℤ)=((∑ i, (w i*M (s i)) : ℕ):ℤ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using sub_eq_zero.mp hs
    exact_mod_cast hz
  have h45 : (∑ i, (w i*M i))=45 := by
    have he (i : Fin 9) : w i*(M i+M (s i))=18*w i := by
      rw [hp]
      have hh : w i=0 ∨ w i=1 := by have := hwidth (p.d i); change p.w (p.d i)=0 ∨ p.w (p.d i)=1; omega
      rcases hh with e|e <;> simp [e]
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>he i)
    simp only [Nat.mul_add,Finset.sum_add_distrib,← Finset.mul_sum,hW,←hWeighted] at hs
    omega
  have hb := hclass j (fun i => w i*M i)
  have heu : (∑ u : Fin (p.n j), (w (p.cls j u).val*M (p.cls j u).val))=∑ u : Fin (p.n j),M (p.cls j u).val := by
    apply Finset.sum_congr rfl
    intro u _
    change p.w (p.d (p.cls j u).val)*M (p.cls j u).val=M (p.cls j u).val
    rw [(p.cls j u).property,hj,one_mul]
  change (∑ u : Fin (p.n j), (w (p.cls j u).val*M (p.cls j u).val)) ≤ ∑ i, (w i*M i) at hb
  rw [heu,h45] at hb
  change (∑ u : Fin (p.n j),p.M (p.cls j u).val)≤45 at hb
  rw [p.balance j] at hb
  have h54 : 54≤∑ g,p.Q j g := by
    have hh : (∑ _g : Fin 9, (6:ℕ))≤∑ g,p.Q j g := by
      apply Finset.sum_le_sum
      intro g _
      simpa only [hj] using p.hminQ j g
    simpa using hh
  omega
#print axioms odd_tail_9_17_25_no_roster_2159
end RectangularH3.EarlyTransport46
