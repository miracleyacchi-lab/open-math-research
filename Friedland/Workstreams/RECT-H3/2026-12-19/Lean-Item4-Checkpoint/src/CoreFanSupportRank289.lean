import CoreFanMotionBudget283

/-! At fixed pairs the kernel of support motion is exactly the product
of the labelled contact-word fibres. The rank identity below retains the
literal velocity restrictions; no independently sampled flag is used. -/
namespace RectangularH3.Projective.MotionLift
open LinearMap Module
noncomputable section
variable {K R V Y G : Type*} [Field K] [Fintype R]
  {C : R → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
  [∀ i, FiniteDimensional K (C i)]
  [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup G] [Module K G]

theorem literal_support_rank289
    (B : (i : R) → C i →ₗ[K] V) (P : Submodule K V)
    (A : ((i : R) → C i) →ₗ[K] Y) (S : Submodule K Y)
    (hS : S ≤ LinearMap.range A)
    (dP : S.comap A →ₗ[K] G)
    (hAuto : ∀ x : (i : R) → C i, (∀ i, B i (x i) ∈ P) → A x ∈ S)
    (hKer : ∀ x : S.comap A, x ∈ LinearMap.ker dP ↔ ∀ i, B i (x.val i) ∈ P)
    (ν c p w : ℕ) (hRC : c ≤ Fintype.card R) (hWP : w ≤ p)
    (hν : finrank K (LinearMap.ker A)=ν)
    (hSpace : finrank K S=(Fintype.card R-c)*p)
    (hFibres : ∀ i, finrank K (P.comap (B i))=p-w) :
    finrank K (LinearMap.range dP)+c*p=ν+Fintype.card R*w := by
  let E : LinearMap.ker dP ≃ₗ[K] ((i : R) → P.comap (B i)) :=
    { toFun := fun x i => ⟨x.val.val i,(hKer x.val).mp x.property i⟩
      invFun := fun y =>
        let h (i : R) := (y i).property
        let z : S.comap A := ⟨fun i => (y i).val,hAuto _ h⟩
        ⟨z,(hKer z).mpr h⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have hker := E.finrank_eq
  rw [Module.finrank_pi_fintype] at hker
  simp only [hFibres, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hker
  have hK : LinearMap.ker A ≤ S.comap A := by
    intro x hx
    change A x ∈ S
    rw [LinearMap.mem_ker.mp hx]
    exact S.zero_mem
  have hR : LinearMap.range (A.domRestrict (S.comap A)) = S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x,hx⟩ := hS hy
      exact ⟨⟨x,by change A x ∈ S; rwa [hx]⟩,hx⟩
  have h := (A.domRestrict (S.comap A)).finrank_range_add_finrank_ker
  rw [hR,LinearMap.ker_domRestrict,(Submodule.comapSubtypeEquivOfLe hK).finrank_eq,
    hν,hSpace] at h
  have hd := dP.finrank_range_add_finrank_ker
  rw [hker] at hd
  have hr :
      (Fintype.card R-c)*p+c*p=Fintype.card R*p := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hRC]
  have hp :
      Fintype.card R*(p-w)+Fintype.card R*w=Fintype.card R*p := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hWP]
  apply Nat.add_right_cancel (m := Fintype.card R*(p-w))
  calc
    (finrank K (LinearMap.range dP)+c*p)+Fintype.card R*(p-w) =
        (finrank K (LinearMap.range dP)+Fintype.card R*(p-w))+c*p := by ac_rfl
    _ = ν+((Fintype.card R-c)*p+c*p) := by rw [hd,← h]; ac_rfl
    _ = ν+(Fintype.card R*(p-w)+Fintype.card R*w) := by rw [hr,hp]
    _ = (ν+Fintype.card R*w)+Fintype.card R*(p-w) := by ac_rfl

#print axioms literal_support_rank289
end
end RectangularH3.Projective.MotionLift
