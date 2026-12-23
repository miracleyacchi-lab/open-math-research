import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Exact obstruction to the old pure numeric roster: each width class
would have width at most two by its quota minimum, contradicting the
required sum of actual widths 70. Arbitrary M, not only balanced M. -/
theorem x2_132053_no_pure_roster0853 :
    ¬ Nonempty (PureNumericRoster1858 13 20 53 165) := by
  classical
  rintro ⟨p⟩
  let w (i : Fin 13) := p.w (p.d i)
  let M := p.M
  let s := finRotate 13
  have hR : (∑ i,M i)=165 := p.hR
  have hrot : (∑ i : Fin 13,M (s i))=165 :=
    (Fintype.sum_equiv s _ _ (fun _=>rfl)).trans hR
  have hp (i : Fin 13) : M i+M (s i)=20+w i := by
    have hh : 20≤M i+M (s i) := by
      simpa only [M,s,Equiv.symm_apply_apply,Nat.add_comm] using p.full (s i)
    have hw : w i=M i+M (s i)-20 := p.weights i
    omega
  have hW : (∑ i,w i)=70 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hp i)
    simp only [Finset.sum_add_distrib,hR,hrot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    omega
  have hclass (j : Fin p.k) :
      (∑ u, M (p.cls j u).val) ≤ ∑ i,M i := by
    calc
      _ = ∑ i : {i : Fin 13 // p.d i=j}, M i.val :=
        Fintype.sum_equiv (p.cls j) _ _ (fun _=>rfl)
      _ ≤ _ := by
        rw [←Finset.subtype_univ (fun i : Fin 13 => p.d i=j),Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
        exact Finset.sum_le_sum (fun i _=>by split_ifs <;> omega)
  have hwidth (j : Fin p.k) : p.w j≤2 := by
    have hb := hclass j
    rw [hR] at hb
    change (∑ u : Fin (p.n j),p.M (p.cls j u).val)≤165 at hb
    rw [p.balance j] at hb
    have hmin : (∑ _g : Fin 13,2*(2*(p.w j+1)-1))≤∑ g,p.Q j g :=
      Finset.sum_le_sum (fun g _=>p.hminQ j g)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hmin
    omega
  have hsum : (∑ i : Fin 13,w i)≤∑ _i : Fin 13,(2:ℕ) :=
    Finset.sum_le_sum (fun i _=>hwidth (p.d i))
  simp only [hW,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hsum
  omega
#print axioms x2_132053_no_pure_roster0853
end RectangularH3.EarlyTransport46
