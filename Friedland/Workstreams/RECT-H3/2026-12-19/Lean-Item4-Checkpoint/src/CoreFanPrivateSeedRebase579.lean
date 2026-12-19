import CoreFanHigherIntrinsicFrame431
import CoreFanPhysicalPrivateJet373

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Filter
open scoped Topology
noncomputable section

variable {H I O : Type} [Fintype I] [Fintype O]
  [DecidableEq I] [DecidableEq O]

def higherPrivateNormalize579 (A : FanPrivate344 H O I) (P : H → Matrix I O ℂ) :
    FanPrivate344 H O I := fun i => A i * (P i * A i)⁻¹

omit [DecidableEq O] in
theorem higher_private_normalization_left579
    (A : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hA : ∀ i, IsUnit (P i * A i).det) :
    ∀ i, P i * higherPrivateNormalize579 A P i=1 := by
  intro i
  change P i * (A i * (P i * A i)⁻¹)=1
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hA i)]

theorem higher_private_normalization_graph579
    (F A : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hA : ∀ i, IsUnit (P i * A i).det) :
    higherPrivateNormalize579 A P = F + (higherPhysicalGraph431 F A P).val := by
  funext i
  let N := higherPrivateNormalize579 A P i
  change N=F i+(1-F i*P i)*N
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,higher_private_normalization_left579 A P hA i,
    Matrix.mul_one]
  abel

theorem private_project_range_rebase579
    (F G : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hF : ∀ i, P i*F i=1) (hG : ∀ i, P i*G i=1) :
    range (fanPrivateProject344 F P)=range (fanPrivateProject344 G P) := by
  have hIncl (X Y : FanPrivate344 H O I) (hX : ∀ i, P i*X i=1) :
      range (fanPrivateProject344 X P)≤range (fanPrivateProject344 Y P) := by
    intro M hM
    obtain ⟨A,rfl⟩ := hM
    let v := fanPrivateProject344 X P A
    refine ⟨v,?_⟩
    funext i
    change (1-Y i*P i)*v i=v i
    have hv : P i * v i=0 := by
      change P i * ((1-X i*P i)*A i)=0
      rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hX i,
        Matrix.one_mul,sub_self,Matrix.zero_mul]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_zero,sub_zero]
  exact le_antisymm (hIncl F G hF) (hIncl G F hG)

theorem higher_private_normalization_derivative579
    (F : FanPrivate344 H O I) (A : ℂ → FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hA : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit (P i*A t i).det)
    (dA : FanPrivate344 H O I)
    (hGraph : ∀ i o j, HasDerivAt
      (fun t => (higherPhysicalGraph431 F (A t) P).val i o j) (dA i o j) 0) :
    ∀ i o j, HasDerivAt (fun t => higherPrivateNormalize579 (A t) P i o j) (dA i o j) 0 := by
  intro i o j
  apply ((hGraph i o j).const_add (F i o j)).congr_of_eventuallyEq
  filter_upwards [hA] with t ht
  exact congrFun (congrFun (congrFun (higher_private_normalization_graph579 F (A t) P ht) i) o) j

#print axioms private_project_range_rebase579
#print axioms higher_private_normalization_derivative579
end
end RectangularH3.FortyEight.SmallWide
