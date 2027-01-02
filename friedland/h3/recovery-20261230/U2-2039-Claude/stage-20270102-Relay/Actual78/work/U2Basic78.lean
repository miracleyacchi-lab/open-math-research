import U2Images78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 19000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
variable {m p0 P k d l:ℕ}
def firstRows (h:p0≤m) : C m →ₗ[ℂ] C p0 := LinearMap.funLeft ℂ ℂ (Fin.castLE h)

theorem first_rows_inj (h:p0≤m) (W:Submodule ℂ (C m)) (sup:∀w∈W,Supp p0 w) :
    Function.Injective ((firstRows h).domRestrict W) := by
  intro x y e
  apply Subtype.ext
  funext j
  by_cases hj:j.val<p0
  · exact congrFun e ⟨j.val,hj⟩
  rw [sup _ x.property j (by omega),sup _ y.property j (by omega)]

theorem first_rows_rank (h:p0≤m) {W:Submodule ℂ (C m)} (sup:∀w∈W,Supp p0 w)
    (w:Basis (Fin d) ℂ ↥W) :
    finrank ℂ (span ℂ (Set.range (fun r=> firstRows h (w r).val)))=d := by
  have li:=w.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (first_rows_inj h W sup))
  exact (finrank_span_eq_card li).trans (Fintype.card_fin d)

theorem slope_subset (S:Slope54 m) (h:P≤m) (he:P≤S.p+1) :
    Function.Injective (fun j:Fin P=>S.vary 0 (Fin.castLE h j)) := by
  intro j k eq
  by_cases e:j=k
  · exact e
  have ne:Fin.castLE h j≠Fin.castLE h k := fun t=>e (Fin.castLE_injective h t)
  have diff (u v:Fin m) (hu:u.val<S.p) (hn:u≠v) : S.vary 0 u≠S.vary 0 v := by
    rw [S.base _ _ hu]
    by_cases hv:v.val<S.p
    · rw [S.base _ _ hv]
      exact fun h=>hn (S.sl.1 h)
    simp only [Slope54.vary,if_neg hv,Pi.zero_apply,zero_mul,add_zero]
    split
    · exact S.sl.2.2.1 _
    exact S.sl.2.1 _
  by_cases hj:j.val<S.p
  · exact (diff _ _ hj ne eq).elim
  have hk:k.val<S.p := by
    have hne:j.val≠k.val:=mt Fin.ext e
    omega
  exact (diff _ _ hk ne.symm eq.symm).elim

/-- Formula (54) in the notation of the actual family (69). -/
theorem diff_eq (hp:p0≤P) (hm:P≤m) (Φ:C m →ₗ[ℂ] C k) (s v w:C m)
    (hw:Supp p0 w) (x:Fin P) :
    (∑ i:Fin p0, (firstRows (hp.trans hm) w i *
      ratio (firstRows hm s) (firstRows hm v) 0 x (Fin.castLE hp i)) •
      Φ (Pi.single (Fin.castLE hm (Fin.castLE hp i)) (1:ℂ))) =
    eval54 Φ s v w (Fin.castLE hm x) := by
  rw [eval54_diag,←sumAxes Φ]
  apply Fintype.sum_of_injective (Fin.castLE (hp.trans hm)) (Fin.castLE_injective _)
  · intro j hj
    have late:p0≤j.val := by
      by_contra! ht
      exact hj ⟨⟨j.val,ht⟩,rfl⟩
    simp [hw _ late]
  intro i
  by_cases e:Fin.castLE hp i=x
  · subst x
    simp [ratio,show Fin.castLE hm (Fin.castLE hp i)=Fin.castLE (hp.trans hm) i from rfl]
  rw [ratio,if_neg e]
  rfl

#print axioms first_rows_rank
#print axioms slope_subset
#print axioms diff_eq
end
end RectangularH3.U2Jan.High77
