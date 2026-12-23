import EarlyGroupedGate0411
import Mathlib.Tactic.Ring
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

def groupedWeight1322551140 {n : ℕ} (d : Fin 13→Fin n) (A : Fin 13→Fin 13→ℕ)
    (g : Fin 13) : ℤ :=
  ∑ j, ((j.val*groupedQuota0411 d A j g : ℕ):ℤ)

def groupedNeed1322551140 (M : Fin 13→ℕ) (g : Fin 13) : ℤ :=
  (((22-M g)*(55-(M g+M ((finRotate 13).symm g))) : ℕ):ℤ) -
    ((179-M g-M ((finRotate 13).symm g) : ℕ):ℤ)

private theorem grouped_weighted_conservation1140 {a n : ℕ}
    (M : Fin a→ℕ) (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ)
    (hrow : ∀ i, (∑ g,A i g)=M i) :
    (∑ g : Fin a,∑ j : Fin n,j.val*groupedQuota0411 d A j g)=
      ∑ i : Fin a,(d i).val*M i := by
  classical
  calc
    _ = ∑ g : Fin a,∑ i : Fin a,(d i).val*A i g := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [groupedQuota0411,Finset.mul_sum,mul_ite,mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ i : Fin a,∑ g : Fin a,(d i).val*A i g := Finset.sum_comm
    _ = _ := by simp only [←Finset.mul_sum,hrow]

/-- Uniform exact slack identity for every old grouped assignment at the
unresolved mixed point. No bound on the number of width classes and no
balanced-owner assumption. -/
theorem grouped132255_slack_total1140 {M : Fin 13→ℕ} {n : ℕ}
    {d : Fin 13→Fin n} {A : Fin 13→Fin 13→ℕ}
    (h : GroupedBudget0411 22 55 179 M d A) :
    (∑ g : Fin 13, (groupedWeight1322551140 d A g-groupedNeed1322551140 M g))=22 := by
  classical
  obtain ⟨hR,hrow,_,_,hM,hct,hfull,hclass,_,_,_⟩:=h
  let s:=finRotate 13
  let F:=fun i : Fin 13 => ((M i:ℤ)*(M i:ℤ)-(M i:ℤ))
  have hW : (∑ g : Fin 13,groupedWeight1322551140 d A g)=
      ∑ i : Fin 13,((d i).val:ℤ)*(M i:ℤ) := by
    dsimp only [groupedWeight1322551140]
    exact_mod_cast grouped_weighted_conservation1140 M d A hrow
  have hshift : (∑ g : Fin 13,((d (s.symm g)).val:ℤ)*(M (s.symm g):ℤ))=
      ∑ i : Fin 13,((d i).val:ℤ)*(M i:ℤ) :=
    Fintype.sum_equiv s.symm _ _ (fun _=>rfl)
  have hF : (∑ g : Fin 13,F (s.symm g))=∑ i : Fin 13,F i :=
    Fintype.sum_equiv s.symm _ _ (fun _=>rfl)
  have hRZ : (∑ i : Fin 13,(M i:ℤ))=179 := by exact_mod_cast hR
  have hpoly (g : Fin 13) :
      ((d (s.symm g)).val:ℤ)*(M (s.symm g):ℤ)-groupedNeed1322551140 M g =
      F (s.symm g)-F g+75*(M g:ℤ)-1031 := by
    have hc := hclass (s.symm g)
    rw [s.apply_symm_apply] at hc
    have hdNat : (d (s.symm g)).val=M (s.symm g)+M g-22 := by
      have hg:=hM g;omega
    have hfull' : 22≤M (s.symm g)+M g := by
      have hg:=hfull g; omega
    have hdZ : ((d (s.symm g)).val:ℤ)=(M (s.symm g):ℤ)+(M g:ℤ)-22 := by
      rw [hdNat,Nat.cast_sub hfull']
      push_cast
      rfl
    have h55 : M g+M (s.symm g)≤55 := by
      have hg:=hct g
      change M g+M (s.symm g)<55 at hg
      omega
    have h179a : M g≤179 := by have hg:=hM g;omega
    have h179b : M (s.symm g)≤179-M g := by
      have hg:=hM g
      have hp:=hM (s.symm g)
      omega
    change _ - ((((22-M g)*(55-(M g+M (s.symm g))) : ℕ):ℤ) -
      ((179-M g-M (s.symm g):ℕ):ℤ)) = _
    rw [hdZ]
    push_cast [Nat.cast_sub (hM g),Nat.cast_sub h55,Nat.cast_sub h179a,Nat.cast_sub h179b]
    dsimp only [F]
    ring
  calc
    _ = ∑ g : Fin 13,(((d (s.symm g)).val:ℤ)*(M (s.symm g):ℤ)-
        groupedNeed1322551140 M g) := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hW,hshift]
    _ = ∑ g : Fin 13,(F (s.symm g)-F g+75*(M g:ℤ)-1031) :=
      Finset.sum_congr rfl (fun g _=>hpoly g)
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [hF,hRZ]
      ring

theorem grouped132255_need_lower1140 {M : Fin 13→ℕ} {n : ℕ}
    {d : Fin 13→Fin n} {A : Fin 13→Fin 13→ℕ}
    (h : GroupedBudget0411 22 55 179 M d A) (g : Fin 13) :
    -22≤groupedNeed1322551140 M g := by
  classical
  let S:=fun j : Fin 13=>groupedWeight1322551140 d A j-groupedNeed1322551140 M j
  have hs : ∀ j,0≤S j := by
    intro j
    apply sub_nonneg.mpr
    simpa only [groupedNeed1322551140,groupedWeight1322551140,Nat.cast_sum] using (h.2.2.2.2.2.2.2.2.2.2 j)
  have hg : S g≤∑ j,S j := Finset.single_le_sum (fun j _=>hs j) (Finset.mem_univ g)
  have hsum : (∑ j,S j)=22 := grouped132255_slack_total1140 h
  rw [hsum] at hg
  have hw : 0≤groupedWeight1322551140 d A g :=
    Finset.sum_nonneg (fun _ _=>Int.natCast_nonneg _)
  dsimp only [S] at hg
  omega

#print axioms grouped132255_slack_total1140
#print axioms grouped132255_need_lower1140
end RectangularH3.Backwards107
