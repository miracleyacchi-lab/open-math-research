import X2PaperFloorRoster2159
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- The §8.37 basic, ordinary-extra and starred labels exhaust the
original M_i physical sites. A star in the generalized raw source can
be selected from an existing extra precisely when y_i>0. The
zero-send owner has neither ordinary extras nor stars. -/
theorem x2_paper_original_labels2159 (M d y : ℕ) (hd : 0<d)
    (hPos : 0 < M-y/d-(if y%d=0 then 0 else 1)) :
    let q := y/d
    let r := y%d
    let e := if r=0 then 0 else 1
    let p := M-q-e
    let single := if r=0 then d else r
    Fintype.card (Fin p ⊕ (Fin q ⊕ Fin e))=M ∧
      (Nonempty (Fin q⊕Fin e) ↔ 0<y) ∧
      (Nonempty (Fin e) ↔ 0<r) ∧
      (r=0 → d-single=0) ∧
      (y=0 → q=0 ∧ e=0 ∧ p=M) := by
  intro q r e p single
  have hr : r<d := Nat.mod_lt y hd
  have hy : r+d*q=y := Nat.mod_add_div y d
  change 0<M-q-e at hPos
  have hp : p+q+e=M := by
    change M-q-e+q+e=M
    omega
  refine ⟨by simp only [Fintype.card_sum,Fintype.card_fin]; omega,?_,?_,?_,?_⟩
  · constructor
    · rintro ⟨x|x⟩
      · have hq : 0<q := Nat.zero_lt_of_lt x.isLt
        have hDQ : 1≤d*q := Nat.mul_pos hd hq
        omega
      · have he : 0<e := Nat.zero_lt_of_lt x.isLt
        have hR : r≠0 := by intro hz; simp [e,hz] at he
        omega
    · intro h
      by_cases hq : q=0
      · have hR : r≠0 := by rw [hq,Nat.mul_zero,add_zero] at hy; omega
        exact ⟨.inr ⟨0,by simp [e,hR]⟩⟩
      · exact ⟨.inl ⟨0,Nat.pos_of_ne_zero hq⟩⟩
  · constructor
    · rintro ⟨x⟩
      have he : 0<e := Nat.zero_lt_of_lt x.isLt
      have hn : r≠0 := by intro h; simp [e,h] at he
      exact Nat.pos_of_ne_zero hn
    · intro h
      exact ⟨⟨0,by simp [e,Nat.ne_of_gt h]⟩⟩
  · intro h
    simp [single,h]
  · intro h
    have hq : q=0 := by change y/d=0; rw [h,Nat.zero_div]
    have hr₀ : r=0 := by change y%d=0; rw [h,Nat.zero_mod]
    simp [p,e,hq,hr₀]

/-- The deleted third axes in §8.36 are exactly the original two
consecutive owners g and p=g−1, not additional formal directions.
Fin c splits into those literal site indices and exactly ℓ_g axes. -/
theorem x2_paper_original_third_split2159 {a b R c : ℕ}
    (g p : Fin a) (hp : finRotate a p=g)
    {F : Fin a → Type*} [∀u,Fintype (F u)]
    (hCard : ∀ u,Fintype.card (F u)=balancedOwner100 a R u)
    (hPair : b ≤ balancedOwner100 a R p+balancedOwner100 a R g)
    (hC : balancedOwner100 a R p+balancedOwner100 a R g ≤ c) :
    let ℓ := c-b-(balancedOwner100 a R p+
      balancedOwner100 a R (finRotate a p)-b)
    Nonempty (Fin c ≃ (F g ⊕ F p) ⊕ Fin ℓ) := by
  intro ℓ
  have hℓ : ℓ+balancedOwner100 a R g+balancedOwner100 a R p=c := by
    dsimp [ℓ]
    rw [hp]
    omega
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_fin,Fintype.card_sum,hCard]
  omega

/-- The existing balanced floor owner is exactly the original
§8.36 decomposition R=a m+h, with the same remainder coordinate. -/
theorem x2_paper_owner_decomposition2159 {a R : ℕ} (ha : 0<a) (i : Fin a) :
    balancedOwner100 a R i =
      R/a + (((i.val+1)*(R%a))/a-(i.val*(R%a))/a) := by
  have hMul (v : ℕ) : v*R/a=v*(R/a)+(v*(R%a))/a := by
    have hFact : v*R=a*(v*(R/a))+v*(R%a) := by
      calc
        v*R=v*(a*(R/a)+R%a) := congrArg (v*·) (by rw [Nat.add_comm,Nat.mod_add_div])
        _=a*(v*(R/a))+v*(R%a) := by ring
    rw [hFact,Nat.mul_add_div ha]
  have hm : i.val*(R%a)/a ≤ (i.val+1)*(R%a)/a :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  change ((i.val+1)*R)/a-(i.val*R)/a=_
  calc
    _ = ((i.val+1)*(R/a)+((i.val+1)*(R%a))/a) -
        (i.val*(R/a)+(i.val*(R%a))/a) :=
      congrArg₂ (·-·) (hMul (i.val+1)) (hMul i.val)
    _ = _ := by
      rw [show (i.val+1)*(R/a)=i.val*(R/a)+R/a by simp [Nat.add_mul]]
      rw [Nat.add_assoc,Nat.add_sub_add_left,Nat.add_sub_assoc hm]

/-- §8.49's strict d_i<K_{i+k+1}, together with the balanced original
owners and d_i≥2, supplies the actual plane-size, pair and triple
capacity gates of the existing cotype chart. -/
theorem x2_paper_floor_cotype2159 {a b R : ℕ} (ha : 0<a) (g : Equiv.Perm (Fin a)) :
    let M := balancedOwner100 a R
    let d := fun u=> M u + M (finRotate a u)-b
    let out := g.trans (finRotate a)
    (∀ u,2≤d u) →
    (∀ u,d u<b-M (out u)) →
    (∀ u,M u≤b) ∧ (∀u v,b≤M u+M v) ∧
      ∀u,M u+M (finRotate a u)+M (out u)≤2*b := by
  intro M d out hD hOut
  have hPair (u v : Fin a) : b≤M u+M v := by
    have hn := balanced_owner_bounds100 ha (R:=R) (finRotate a u)
    have hv := balanced_owner_bounds100 ha (R:=R) v
    have hd := hD u
    change 2≤M u+M (finRotate a u)-b at hd
    change R/a≤M (finRotate a u) ∧ M (finRotate a u)≤R/a+1 at hn
    change R/a≤M v ∧ M v≤R/a+1 at hv
    omega
  refine ⟨fun u=>?_,hPair,fun u=>?_⟩
  · have h := hOut (out.symm u)
    rw [Equiv.apply_symm_apply] at h
    omega
  · have h := hOut u
    change M u+M (finRotate a u)-b < b-M (out u) at h
    have hp := hPair u (finRotate a u)
    omega

#print axioms x2_paper_original_labels2159
#print axioms x2_paper_original_third_split2159
#print axioms x2_paper_owner_decomposition2159
#print axioms x2_paper_floor_cotype2159
end RectangularH3.X2
