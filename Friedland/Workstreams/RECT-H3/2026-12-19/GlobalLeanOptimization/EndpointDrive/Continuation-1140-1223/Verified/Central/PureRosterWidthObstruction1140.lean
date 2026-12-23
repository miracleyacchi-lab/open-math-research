import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Every width class of the old pure roster pays a minimum quota to
all a receivers.  At fixed total marks r this bounds every actual
width by W, and the cyclic width sum can contradict that bound.
Arbitrary owner multiplicities are allowed. -/
theorem no_pure_roster_of_width_cap1140 {a b c r W : ℕ}
    (hcap : r<a*(2*(2*(W+2)-1)))
    (hpressure : a*b+a*W<2*r) :
    ¬ Nonempty (PureNumericRoster1858 a b c r) := by
  classical
  rintro ⟨p⟩
  let w (i : Fin a) := p.w (p.d i)
  let M := p.M
  let s := finRotate a
  have hR : (∑ i,M i)=r := p.hR
  have hrot : (∑ i : Fin a,M (s i))=r :=
    (Fintype.sum_equiv s _ _ (fun _=>rfl)).trans hR
  have hp (i : Fin a) : M i+M (s i)=b+w i := by
    have hh : b≤M i+M (s i) := by
      simpa only [M,s,Equiv.symm_apply_apply,Nat.add_comm] using p.full (s i)
    have hw : w i=M i+M (s i)-b := p.weights i
    omega
  have hwidthSum : a*b+(∑ i,w i)=2*r := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hp i)
    simp only [Finset.sum_add_distrib,hR,hrot,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    omega
  have hclass (j : Fin p.k) :
      (∑ u, M (p.cls j u).val)≤∑ i,M i := by
    calc
      _ = ∑ i : {i : Fin a // p.d i=j}, M i.val :=
        Fintype.sum_equiv (p.cls j) _ _ (fun _=>rfl)
      _ ≤ _ := by
        rw [←Finset.subtype_univ (fun i : Fin a => p.d i=j),
          Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
        exact Finset.sum_le_sum (fun i _=>by split_ifs <;> omega)
  have hwidth (j : Fin p.k) : p.w j≤W := by
    have hj := hclass j
    rw [hR] at hj
    change (∑ u : Fin (p.n j),p.M (p.cls j u).val)≤r at hj
    rw [p.balance j] at hj
    have hmin : (∑ _g : Fin a,2*(2*(p.w j+1)-1))≤∑ g,p.Q j g :=
      Finset.sum_le_sum (fun g _=>p.hminQ j g)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hmin
    by_contra! h
    have hm : 2*(2*(W+2)-1)≤2*(2*(p.w j+1)-1) := by omega
    have hh := Nat.mul_le_mul_left a hm
    omega
  have hsum : (∑ i,w i)≤∑ _i : Fin a,W :=
    Finset.sum_le_sum (fun i _=>hwidth (p.d i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hsum
  omega

theorem mixed132255_no_pure_roster1140 :
    ¬ Nonempty (PureNumericRoster1858 13 22 55 179) :=
  no_pure_roster_of_width_cap1140 (W:=2) (by decide) (by decide)

#print axioms no_pure_roster_of_width_cap1140
#print axioms mixed132255_no_pure_roster1140
end RectangularH3.EarlyTransport46
