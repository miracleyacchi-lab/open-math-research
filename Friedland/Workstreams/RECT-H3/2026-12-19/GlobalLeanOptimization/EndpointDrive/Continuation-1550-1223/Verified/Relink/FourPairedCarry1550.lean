import FourPairedLeading1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section
theorem paired_q1_carry1550 {l q v s : ℕ} (hq : 0<q) (hv : v<l) (hs : s≤l)
    (π : Equiv.Perm (Fin l)) (hπ : ∀ j,(π j).val=(j.val+v)%l)
    (β : Fin l→ℂ) (hβ : ∀j,β j≠0)
    (M:Matrix (Fin l) (Fin l) ℂ[X])
    (hM:∀i j,natDegree (M i j)≤carryDegrees1338 l q v j)
    (hLead:∀i j,(M i j).coeff (carryDegrees1338 l q v j)=if i=π j then β j else 0)
    (h0:∀i j,(M i j).coeff 0=if i=j then 1 else 0)
    (g : Fin l→ℂ[X])
    (hf : ∀i, ((M)*ᵥ g) i=0 ∨
      natDegree (((M)*ᵥ g) i)<q+1)
    (hfirst : s≠0 → ∀j, j.val<l-s →
      (((M)*ᵥ g) j).coeff 0=0) :
    let F := M*ᵥg
    (∀ i : Fin l, i.val<(if s=0 then v else l+v-s) → (F i).coeff q=0) ∧
      ((∀i : Fin l,(F i).coeff q=0) → F=0) := by
  let d := carryDegrees1338 l q v
  let F := M*ᵥg
  have hd := carryDegrees_pos1338 (l:=l) (v:=v) hq
  have hG:=paired_degree_bound1550 M π β d hM hLead hβ hd g hf
  have htop : ∀j : Fin l, (F (π j)).coeff q=
      if j.val<l-v then β j*(g j).coeff 0 else 0 := by
    intro j
    have he:=paired_leading_read1550 (K:=q) M π β d hM hLead g
      (fun j hj=>Nat.lt_succ_iff.mp (hG j hj)) j
    change (F (π j)).coeff q=_ at he
    by_cases hj:j.val<l-v
    · simpa [d,carryDegrees1338,hj] using he
    · simpa [d,carryDegrees1338,hj] using he
  have hzero (j : Fin l) (p : ℕ) (hp : q+1≤p+d j) : (g j).coeff p=0 := by
    by_cases hj:g j=0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have:=hG j hj;omega)
  have horigin (j : Fin l) : (F j).coeff 0=(g j).coeff 0 :=
    paired_const_read1550 M h0 g j
  change (∀i : Fin l,i.val<(if s=0 then v else l+v-s)→(F i).coeff q=0) ∧
    ((∀i,(F i).coeff q=0)→F=0)
  constructor
  · intro i hi
    obtain ⟨j,rfl⟩:=π.surjective i
    rw [htop]
    by_cases hj : j.val<l-v
    · rw [if_pos hj]
      have hπj : (π j).val=j.val+v := by
        rw [hπ,Nat.mod_eq_of_lt (by omega)]
      by_cases hs0 : s=0
      · rw [if_pos hs0] at hi
        omega
      · rw [if_neg hs0] at hi
        have hj' : j.val<l-s := by omega
        have hz : (g j).coeff 0=0 := (horigin j).symm.trans (hfirst hs0 j hj')
        rw [hz,mul_zero]
    · rw [if_neg hj]
  · intro hz
    have hg : g=0 := by
      funext j
      ext p
      change (g j).coeff p=0
      by_cases hp0 : p=0
      · subst p
        by_cases hj : j.val<l-v
        · have h := hz (π j)
          rw [htop,if_pos hj] at h
          exact (mul_eq_zero.mp h).resolve_left (hβ j)
        · apply hzero
          simp [d,carryDegrees1338,hj]
      · apply hzero
        have hDj : q≤d j := carryDegrees_ge1338 j
        omega
    change M*ᵥg=0
    rw [hg,Matrix.mulVec_zero]

/-- §6.13(iii). 0<s<v. The first coefficient lies in W's final s
coordinates; the highest coefficient lies in the final ℓ-v+s coordinates.
The U-linear and W-constant coefficients are disjoint after the shift,
so a zero highest coefficient forces the entire interval to vanish. -/
theorem paired_q2_carry1550 {l q v s : ℕ} (hq : 0<q) (hv : v<l)
    (hs : 0<s) (hsv : s<v)
    (π : Equiv.Perm (Fin l)) (hπ : ∀j,(π j).val=(j.val+v)%l)
    (β : Fin l→ℂ) (hβ : ∀j,β j≠0)
    (M:Matrix (Fin l) (Fin l) ℂ[X])
    (hM:∀i j,natDegree (M i j)≤carryDegrees1338 l q v j)
    (hLead:∀i j,(M i j).coeff (carryDegrees1338 l q v j)=if i=π j then β j else 0)
    (h0:∀i j,(M i j).coeff 0=if i=j then 1 else 0)
    (g : Fin l→ℂ[X])
    (hf : ∀i, ((M)*ᵥ g) i=0 ∨
      natDegree (((M)*ᵥ g) i)<q+2)
    (hfirst : ∀j,j.val<l-s →
      (((M)*ᵥ g) j).coeff 0=0) :
    let F := M*ᵥg
    (∀ i : Fin l, i.val<v-s → (F i).coeff (q+1)=0) ∧
      ((∀i : Fin l,(F i).coeff (q+1)=0) → F=0) := by
  let d := carryDegrees1338 l q v
  let F := M*ᵥg
  have hd := carryDegrees_pos1338 (l:=l) (v:=v) hq
  have hG:=paired_degree_bound1550 M π β d hM hLead hβ hd g hf
  have htop : ∀j : Fin l, (F (π j)).coeff (q+1)=
      β j*(if j.val<l-v then (g j).coeff 1 else (g j).coeff 0) := by
    intro j
    have he:=paired_leading_read1550 (K:=q+1) M π β d hM hLead g
      (fun j hj=>by have:=hG j hj;omega) j
    change (F (π j)).coeff (q+1)=_ at he
    by_cases hj:j.val<l-v
    · simpa [d,carryDegrees1338,hj] using he
    · simpa [d,carryDegrees1338,hj] using he
  have hzero (j : Fin l) (p : ℕ) (hp : q+2≤p+d j) : (g j).coeff p=0 := by
    by_cases hj:g j=0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have:=hG j hj;omega)
  have hfirstg (j : Fin l) (hj : j.val<l-s) : (g j).coeff 0=0 :=
    (paired_const_read1550 M h0 g j).symm.trans (hfirst j hj)
  change (∀i : Fin l,i.val<v-s→(F i).coeff (q+1)=0) ∧
    ((∀i,(F i).coeff (q+1)=0)→F=0)
  constructor
  · intro i hi
    obtain ⟨j,rfl⟩:=π.surjective i
    rw [htop]
    by_cases hj : j.val<l-v
    · have hπj : (π j).val=j.val+v := by
        rw [hπ,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg hj]
      have hπj : (π j).val=j.val+v-l := by
        rw [hπ,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      have hj' : j.val<l-s := by omega
      rw [hfirstg j hj',mul_zero]
  · intro hz
    have hg : g=0 := by
      funext j
      ext p
      change (g j).coeff p=0
      by_cases hj : j.val<l-v
      · by_cases hp0 : p=0
        · subst p
          exact hfirstg j (by omega)
        · by_cases hp1 : p=1
          · subst p
            have h := hz (π j)
            rw [htop,if_pos hj] at h
            exact (mul_eq_zero.mp h).resolve_left (hβ j)
          · apply hzero
            have hh : d j=q := if_pos hj
            omega
      · by_cases hp0 : p=0
        · subst p
          have h := hz (π j)
          rw [htop,if_neg hj] at h
          exact (mul_eq_zero.mp h).resolve_left (hβ j)
        · apply hzero
          have hh : d j=q+1 := if_neg hj
          omega
    change M*ᵥg=0
    rw [hg,Matrix.mulVec_zero]


#print axioms paired_q1_carry1550
#print axioms paired_q2_carry1550
end
end RectangularH3.Four.V24
