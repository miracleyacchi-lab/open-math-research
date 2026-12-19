import CoreFanLiteralGauge463
import CoreFanPairGauge461
import CoreFanFullStationaryAssembly362
import CoreFanLowChartBudget313

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section

def literalPairVelocity465 {a b c r : ℕ} (u : Arm293 a b c r → ℂ) (i : Fin r) :
    PairArm300 a b → ℂ :=
  Sum.elim (fun j => u (i,.inl j)) (fun k => u (i,.inr (.inl k)))

def literalPairProjection465 {a b c r : ℕ} (m : Mark293 a b c r) :
    (Arm293 a b c r → ℂ) →ₗ[ℂ] (Fin r → ((Fin a × Fin b → ℂ) ⧸
      rawRadialSpan313 (literalMarkPack294 m))) :=
  LinearMap.pi fun i => (rawRadialSpan313 (literalMarkPack294 m)).mkQ.comp
    ((literalPairMatrix362 m i).mulVecLin.comp
      (LinearMap.pi (Sum.elim (fun j => LinearMap.proj (i,.inl j))
        (fun k => LinearMap.proj (i,.inr (.inl k))))))

theorem literal_left_pair_projection_kernel465 {a b c r : ℕ} (m : Mark293 a b c r)
    (hx : ∀ i, ∃ j, m.x i j≠0) (hy : ∀ i, ∃ j, m.y i j≠0)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    ker ((literalJac293 m).transpose.mulVecLin) ⊓ ker (literalPairProjection465 m) =
      range (literalGauge463 m) := by
  classical
  let R := rawRadialSpan313 (literalMarkPack294 m)
  let X := literalPairMatrix362 m
  let rad := literalRadial302 (literalMarkPack294 m)
  have hproj (u : Arm293 a b c r → ℂ) (i : Fin r) :
      literalPairProjection465 m u i = R.mkQ (X i *ᵥ literalPairVelocity465 u i) := by
    apply congrArg (fun w => R.mkQ (X i *ᵥ w))
    funext p
    cases p <;> rfl
  apply le_antisymm
  · intro u hu
    obtain ⟨huL,huR⟩ := Submodule.mem_inf.mp hu
    have hs (i : Fin r) :
        ∃ α β : ℂ, (∀ a, u (i,.inl a)=α*m.x i a) ∧
          (∀ b, u (i,.inr (.inl b))=β*m.y i b) := by
      have hu0 := congrFun (LinearMap.mem_ker.mp huR) i
      rw [hproj,Pi.zero_apply] at hu0
      have hm : X i *ᵥ literalPairVelocity465 u i ∈ R := by simpa using hu0
      have hr : X i *ᵥ literalPairVelocity465 u i ∈ R ⊓ range (X i).mulVecLin :=
        ⟨hm,⟨literalPairVelocity465 u i,rfl⟩⟩
      rw [show R ⊓ range (X i).mulVecLin=Submodule.span ℂ {rad i} from hR i] at hr
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hr
      obtain ⟨j,hj⟩ := hx i
      obtain ⟨k,hk⟩ := hy i
      have h (a b) : u (i,.inl a)*m.y i b + m.x i a*u (i,.inr (.inl b))=c*(m.x i a*m.y i b) := by
        have hh := congrFun hc (a,b)
        change c * rad i (a,b)=(literalPairMatrix362 m i *ᵥ literalPairVelocity465 u i) (a,b) at hh
        rw [literal_pair_read362] at hh
        simpa only [rad,literalRadial302,literalMarkOf_pack294,literalPairVelocity465,
          Sum.elim_inl,Sum.elim_inr] using hh.symm
      obtain ⟨α,β,ha,hb,_⟩ := pair_radial_gauge461 (m.x i) (fun a => u (i,.inl a)) (m.y i) (fun b => u (i,.inr (.inl b))) j k hj hk c h
      exact ⟨α,β,ha,hb⟩
    choose α β ha hb using hs
    have hz (k : Fin c) :
        (fun i => (α i+β i)*m.z i k+u (i,.inr (.inr k)))=0 := by
      funext i
      apply (linearIndependent_iff'.mp hInd) Finset.univ _ _ i (Finset.mem_univ i)
      funext p
      have h := congrFun (LinearMap.mem_ker.mp huL) (p,k)
      change ((literalJac293 m).transpose *ᵥ u) (p,k)=0 at h
      rw [literalJac_apply293] at h
      simp only [ha,hb] at h
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      rw [← h]
      apply Finset.sum_congr rfl
      intro j _
      rw [literalRadial302,literalMarkOf_pack294]
      ring
    refine ⟨fun i => (α i,β i),?_⟩
    funext p
    rcases p with ⟨i,j|j|k⟩
    · change m.x i j*α i=u (i,.inl j)
      rw [ha,mul_comm]
    · change m.y i j*β i=u (i,.inr (.inl j))
      rw [hb,mul_comm]
    · change (-m.z i k)*(α i+β i)=u (i,.inr (.inr k))
      have h := congrFun (hz k) i
      change (α i+β i)*m.z i k+u (i,.inr (.inr k))=0 at h
      linear_combination -h
  · rintro _ ⟨u,rfl⟩
    refine ⟨LinearMap.mem_ker.mpr (literalGauge_left_null463 m u),?_⟩
    apply LinearMap.mem_ker.mpr
    funext i
    rw [hproj]
    have he : X i *ᵥ literalPairVelocity465 (literalGauge463 m u) i =
        ((u i).1+(u i).2) • rad i := by
      funext p
      change (literalPairMatrix362 m i *ᵥ literalPairVelocity465 (literalGauge463 m u) i) p=_
      rw [literal_pair_read362]
      change (m.x i p.1*(u i).1)*m.y i p.2+m.x i p.1*(m.y i p.2*(u i).2)=
        ((u i).1+(u i).2)*(m.x i p.1*m.y i p.2)
      ring
    rw [he]
    have hh : ((u i).1+(u i).2) • rad i∈R :=
      R.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    change R.mkQ _=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hh

#print axioms literal_left_pair_projection_kernel465
end
end RectangularH3.FortyEight.SmallWide
