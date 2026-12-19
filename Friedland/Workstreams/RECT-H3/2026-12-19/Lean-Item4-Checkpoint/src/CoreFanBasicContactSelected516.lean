import CoreFanContactTensor286
import CoreFanTensorUpper403

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct BigOperators
noncomputable section

theorem basic_contact_selected516 {K Z S I : Type*} [Field K] [Fintype I]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (A : I → Submodule K Z) (B : I → Submodule K S)
    (U : Finset I) (f : U → Z) (g m : ℕ)
    (hf : LinearIndependent K f) (hSel : ∀ i : U, f i∈A i.val)
    (hRank : finrank K Z=g+U.card) (hB : ∀ i : U, finrank K (B i.val)=m)
    (hOut : (⨆ i : {i // i∉U}, B i.val)=⊤)
    (hProj : ∀ i : {i // i∉U}, Function.Surjective
      ((Submodule.span K (Set.range f)).mkQ.domRestrict (A i.val))) :
    g*finrank K S+U.card*m≤finrank K (labelledContactTensor403 A B) := by
  classical
  let P := Submodule.span K (Set.range f)
  let M := labelledContactTensor403 A B
  have hP : finrank K P=U.card := by
    unfold P
    rw [finrank_span_eq_card hf]
    simp
  have hQ : finrank K (Z ⧸ P)=g := by
    have h := P.finrank_quotient_add_finrank
    rw [hRank,hP] at h
    omega
  obtain ⟨coords,hCoords⟩ := fan_contact_tensor_coords286 hf
  have hF (i : U) : P.mkQ (f i)=0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hChosen (i : U) (s : B i.val) : f i ⊗ₜ[K] (s:S)∈M :=
    Submodule.subset_span ⟨i.val,⟨f i,hSel i⟩,s,rfl⟩
  have hOther (i : {i // i∉U}) (z : A i.val) (s : B i.val) : (z:Z) ⊗ₜ[K] (s:S)∈M :=
    Submodule.subset_span ⟨i.val,z,s,rfl⟩
  have h := fan_contact_tensor_actual_lower286 M P.mkQ f coords hF hCoords
    (fun i : U => B i.val) (fun i : {i // i∉U} => A i.val) (fun i : {i // i∉U} => B i.val)
    hChosen hOther hOut hProj
  rw [hQ] at h
  have hsum : (∑ i : U, finrank K (B i.val))=U.card*m := by
    calc
      _ = ∑ _ : U, m := Finset.sum_congr rfl (fun i _ => hB i)
      _ = _ := by simp
  rw [hsum] at h
  exact h

#print axioms basic_contact_selected516
end
end RectangularH3.FortyEight.SmallWide
