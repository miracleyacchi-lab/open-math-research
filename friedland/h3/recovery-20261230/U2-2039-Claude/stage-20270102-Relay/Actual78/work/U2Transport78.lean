import U2Interface77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 19000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {m k : ℕ} {H : Submodule ℂ (C b)} {Q : C b →ₗ[ℂ] C k}

/-- A concrete chart on the quotient at B. -/
def projected (Q : C b →ₗ[ℂ] C k) (φ : C m →ₗ[ℂ] C b) (s : C m) (x : ℂ) :=
  (Q.comp φ).comp (diagonal (weight s x))

theorem kill_iff (ker : LinearMap.ker Q=H) (v:C b) :
    Q v=0 ↔ H.mkQ v=0 := by
  rw [←LinearMap.mem_ker,←LinearMap.mem_ker,ker,ker_mkQ]

theorem projected_rank (ker : LinearMap.ker Q=H) (φ : C m →ₗ[ℂ] C b) (s:C m)
    (x:ℂ) (W:Submodule ℂ (C m)) :
    finrank ℂ ↥(W.map (projected Q φ s x)) =
      finrank ℂ ↥(W.map (project54 H φ s x)) := by
  let F := (projected Q φ s x).domRestrict W
  let G := (project54 H φ s x).domRestrict W
  have hh : LinearMap.ker F=LinearMap.ker G := by
    apply Submodule.ext
    intro w
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact kill_iff ker _
  have hF:=LinearMap.finrank_range_add_finrank_ker F
  have hG:=LinearMap.finrank_range_add_finrank_ker G
  rw [hh] at hF
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict]
  exact Nat.add_right_cancel (hF.trans hG.symm)

theorem distinct_of_dim (F:C m →ₗ[ℂ] C k) (W:Submodule ℂ (C m))
    (hd:finrank ℂ ↥(W.map F)=finrank ℂ ↥W) :
    Function.Injective (F.domRestrict W) := by
  have h:=LinearMap.finrank_range_add_finrank_ker (F.domRestrict W)
  rw [LinearMap.range_domRestrict,hd] at h
  rw [←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero]
  omega

/-- Exact contribution from the p basic positions, independently of how
the remaining positions were filled. -/
theorem basic_sum (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (i:Fin a)
    {p0:ℕ} (hp:p0≤T.M i.val) (w:C (T.M i.val)) (hw:Supp p0 w)
    (s:C (T.M i.val)) (x:ℂ) (Q:C b →ₗ[ℂ] C k) :
    Q (weighted u Y i (diagonal (weight s x) w)) =
      ∑ j:Fin p0, ((s (Fin.castLE hp j)-x)⁻¹ * w (Fin.castLE hp j)) •
        Q (Y (u ⟨i,Fin.castLE hp j⟩)) := by
  rw [weighted,map_sum]
  simp only [map_smul]
  symm
  apply Fintype.sum_of_injective (Fin.castLE hp) (Fin.castLE_injective hp)
  · intro j hj
    have gj:p0≤j.val := by
      by_contra! ht
      exact hj ⟨⟨j.val,ht⟩,rfl⟩
    simp [diagonal,hw j gj]
  intro j
  rfl

theorem prev_target (ha:3≤a) (i:Fin a) :
    Compact.B (prev59 i)=killedGroup i := by
  rw [Compact.B,Compact.A,(cycle59 ha i).2.1]
  apply Fin.ext
  simp only [next59,killedGroup]
  by_cases h:i.val+2<a
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

#print axioms projected_rank
#print axioms distinct_of_dim
#print axioms basic_sum
#print axioms prev_target
end
end RectangularH3.U2Jan.High77
