import FourCyclicCoefficient1338
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

def carryDegrees1338 (l q v : ℕ) : Fin l→ℕ := fun j=>if j.val<l-v then q else q+1

theorem carryDegrees_pos1338 {l q v : ℕ} (hq : 0<q) (j : Fin l) :
    0<carryDegrees1338 l q v j := by
  unfold carryDegrees1338
  split_ifs <;> omega

theorem carryDegrees_ge1338 {l q v : ℕ} (j : Fin l) :
    q≤carryDegrees1338 l q v j := by
  unfold carryDegrees1338
  split_ifs <;> omega

/-- Width at most q: the complete interval has no surviving coefficient. -/
theorem cyclic_width_le_q_zero1338 {l q v N : ℕ} (hq:0<q) (hN : N≤q)
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (hβ : ∀j,β j≠0)
    (g : Fin l→ℂ[X])
    (hf : ∀ i, ((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i)<N) :
    cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg=0 := by
  have hg : g=0 := by
    funext j
    ext p
    change (g j).coeff p=0
    exact cyclic_poly_coeff_zero_above1338 π β _ hβ (carryDegrees_pos1338 hq) g hf j p
      (by have := carryDegrees_ge1338 (q:=q) (v:=v) j;omega)
  rw [hg,Matrix.mulVec_zero]

/-- §6.13(i),(ii). The first column is either uncarried (s=0) or
supported in the last s coordinates. The last column lies in the last
ℓ-v (uncarried) or s-v (carried) coordinates. If this last column
vanishes, backward substitution kills all columns of the interval. -/
theorem cyclic_q1_carry1338 {l q v s : ℕ} (hq : 0<q) (hv : v<l) (hs : s≤l)
    (π : Equiv.Perm (Fin l)) (hπ : ∀ j,(π j).val=(j.val+v)%l)
    (β : Fin l→ℂ) (hβ : ∀j,β j≠0) (g : Fin l→ℂ[X])
    (hf : ∀i, ((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i)<q+1)
    (hfirst : s≠0 → ∀j, j.val<l-s →
      (((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) j).coeff 0=0) :
    let F := cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg
    (∀ i : Fin l, i.val<(if s=0 then v else l+v-s) → (F i).coeff q=0) ∧
      ((∀i : Fin l,(F i).coeff q=0) → F=0) := by
  let d := carryDegrees1338 l q v
  let F := cyclicPolyMatrix1338 π β d*ᵥg
  have hd := carryDegrees_pos1338 (l:=l) (v:=v) hq
  have htop : ∀j : Fin l, (F (π j)).coeff q=
      if j.val<l-v then β j*(g j).coeff 0 else 0 :=
    cyclic_width_q1_top1338 (v:=v) hq π β hβ g hf
  have hzero (j : Fin l) (p : ℕ) (hp : q+1≤p+d j) : (g j).coeff p=0 :=
    cyclic_poly_coeff_zero_above1338 π β d hβ hd g hf j p hp
  have horigin (j : Fin l) : (F j).coeff 0=(g j).coeff 0 :=
    cyclic_poly_coeff_origin1338 π β d hd g j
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
    change cyclicPolyMatrix1338 π β d*ᵥg=0
    rw [hg,Matrix.mulVec_zero]

/-- §6.13(iii). 0<s<v. The first coefficient lies in W's final s
coordinates; the highest coefficient lies in the final ℓ-v+s coordinates.
The U-linear and W-constant coefficients are disjoint after the shift,
so a zero highest coefficient forces the entire interval to vanish. -/
theorem cyclic_q2_carry1338 {l q v s : ℕ} (hq : 0<q) (hv : v<l)
    (hs : 0<s) (hsv : s<v)
    (π : Equiv.Perm (Fin l)) (hπ : ∀j,(π j).val=(j.val+v)%l)
    (β : Fin l→ℂ) (hβ : ∀j,β j≠0) (g : Fin l→ℂ[X])
    (hf : ∀i, ((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) i)<q+2)
    (hfirst : ∀j,j.val<l-s →
      (((cyclicPolyMatrix1338 π β (carryDegrees1338 l q v))*ᵥ g) j).coeff 0=0) :
    let F := cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg
    (∀ i : Fin l, i.val<v-s → (F i).coeff (q+1)=0) ∧
      ((∀i : Fin l,(F i).coeff (q+1)=0) → F=0) := by
  let d := carryDegrees1338 l q v
  let F := cyclicPolyMatrix1338 π β d*ᵥg
  have hd := carryDegrees_pos1338 (l:=l) (v:=v) hq
  have htop : ∀j : Fin l, (F (π j)).coeff (q+1)=
      β j*(if j.val<l-v then (g j).coeff 1 else (g j).coeff 0) :=
    cyclic_width_q2_top1338 (v:=v) hq π β hβ g hf
  have hzero (j : Fin l) (p : ℕ) (hp : q+2≤p+d j) : (g j).coeff p=0 :=
    cyclic_poly_coeff_zero_above1338 π β d hβ hd g hf j p hp
  have hfirstg (j : Fin l) (hj : j.val<l-s) : (g j).coeff 0=0 :=
    (cyclic_poly_coeff_origin1338 π β d hd g j).symm.trans (hfirst j hj)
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
    change cyclicPolyMatrix1338 π β d*ᵥg=0
    rw [hg,Matrix.mulVec_zero]

#print axioms cyclic_width_le_q_zero1338
#print axioms cyclic_q1_carry1338
#print axioms cyclic_q2_carry1338
end
end RectangularH3.Four.V24
