import ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

/-! Actual coordinate normalization for the retained overmark theorem.
No maximal-rank assumption is used here. A change of the two long
bases and independent nonzero rescalings of the first vectors preserve
the rank lower bound of the literal mixed tangent. -/

namespace ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates

open Matrix GroupedCollisionGlue TripleOwnConormal TripleMinrankOpen
open TripleKernelGroupAssembly
open scoped BigOperators Classical

variable {m d E : ℕ}

abbrev Cell (m : ℕ) := Fin 3 × Fin m × Fin m

noncomputable def mixed (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Matrix (Cell m) (Col m d E) ℂ := by
  classical
  exact fun q c => match c with
  | .inl c => tangent X Y Z q c
  | .inr (p,l) => if l=q.1 then v (p,.inl q.2.1)*v (p,.inr q.2.2) else 0

theorem partial_eq (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    «partial» s t u=mixed (ownX s t u) (ownY u) (ownZ u) (ext u) := rfl

noncomputable abbrev MixedKer (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :=
  LinearMap.ker (mixed X Y Z v).transpose.mulVecLin

theorem column_eval (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (F : Tensor (Fin m)) (c : Col m d E) :
    (∑ q,F q*mixed X Y Z v q c)=
    match c with
    | .inl (p,.inl l) => eval3 F (EvenBorderWitness.unit l) (Y p) (Z p)
    | .inl (p,.inr (.inl j)) => eval3 F (X p) (EvenBorderWitness.unit j) (Z p)
    | .inl (p,.inr (.inr j)) => eval3 F (X p) (Y p) (EvenBorderWitness.unit j)
    | .inr (p,l) => eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j)) := by
  classical
  rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j=q.2.1 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : k=q.2.2 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;>
      simp [mixed,EvenBorderWitness.unit,h,eq_comm]; ring

theorem mem_iff (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (F : Tensor (Fin m)) :
    F ∈ MixedKer X Y Z v ↔ Conormal X Y Z F ∧ Radial v F := by
  classical
  constructor
  · intro h
    have hz := LinearMap.mem_ker.mp h
    have H (c : Col m d E) : (∑ q,F q*mixed X Y Z v q c)=0 := by
      have hc := congrFun hz c
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
        Matrix.transpose_apply,Pi.zero_apply,mul_comm] using hc
    constructor
    · apply TensorBorderDuality.conormal_of_columns
      intro c
      exact H (.inl c)
    · intro p l
      have hc := H (.inr (p,l))
      rw [column_eval] at hc
      change eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j))=0 at hc
      rw [EvenBorderWitness.eval_first] at hc
      exact hc
  · rintro ⟨ho,hr⟩
    rw [LinearMap.mem_ker]
    funext c
    change (∑ q,mixed X Y Z v q c*F q)=0
    rw [show (∑ q,mixed X Y Z v q c*F q)=(∑ q,F q*mixed X Y Z v q c) by
      apply Finset.sum_congr rfl
      intro q _
      exact mul_comm _ _,column_eval]
    rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
    · exact ho.1 p _
    · exact ho.2.1 p _
    · exact ho.2.2 p _
    · change eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j))=0
      rw [EvenBorderWitness.eval_first]
      exact hr p l

/-- The actual dual change of the two long bases. -/
noncomputable def pull (A B : Matrix (Fin m) (Fin m) ℂ) :
    Tensor (Fin m) →ₗ[ℂ] Tensor (Fin m) where
  toFun F q := ∑ j : Fin m,∑ k : Fin m,
    A j q.2.1*B k q.2.2*F (q.1,j,k)
  map_add' F H := by
    funext q
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    funext q
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- A sum identity for the two separate long-axis linear maps.
The original three-factor evaluation, including every variation,
is preserved by this coordinate transport. -/
theorem pull_eval (A B : Matrix (Fin m) (Fin m) ℂ)
    (F : Tensor (Fin m)) (x : Fin 3 → ℂ) (y z : Fin m → ℂ) :
    eval3 (pull A B F) x y z=eval3 F x (A.mulVec y) (B.mulVec z) := by
  classical
  simp only [eval3,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    pull,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  -- Move both original long coordinates to the outside.
  calc
    _ = ∑ i : Fin m,∑ j : Fin m,∑ p : Fin m,∑ q : Fin m,
      F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ p : Fin m,∑ q : Fin m,∑ i : Fin m,∑ j : Fin m,
      F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
      calc
        _ = ∑ i : Fin m,∑ p : Fin m,∑ j : Fin m,∑ q : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ p : Fin m,∑ i : Fin m,∑ j : Fin m,∑ q : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := Finset.sum_comm
        _ = ∑ p : Fin m,∑ i : Fin m,∑ q : Fin m,∑ j : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      -- The expanded RHS enumerates the two long coordinates in reverse.
      calc
        (∑ i : Fin m,∑ j : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j)) =
            ∑ j : Fin m,∑ i : Fin m,
              F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- If both long maps are onto, their dual pullback is injective.
Test on the actual three coordinate units, not on formal variables. -/
theorem pull_injective (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec) :
    Function.Injective (pull A B) := by
  intro F H h
  funext q
  obtain ⟨l,j,k⟩ := q
  obtain ⟨y,hy⟩ := hA (EvenBorderWitness.unit j)
  obtain ⟨z,hz⟩ := hB (EvenBorderWitness.unit k)
  have he := congrArg (fun T : Tensor (Fin m) =>
    eval3 T (EvenBorderWitness.unit l) y z) h
  rw [pull_eval,pull_eval,hy,hz,EvenBorderWitness.eval_basis,
    EvenBorderWitness.eval_basis] at he
  exact he

theorem eval_scale_first (F : Tensor (Fin m)) (c : ℂ)
    (x : Fin 3 → ℂ) (y z : Fin m → ℂ) :
    eval3 F (fun l => c*x l) y z=c*eval3 F x y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The old conormal injects into the normalized conormal. The
independent scale c_p is nonzero for every genuine own mark. -/
theorem pull_mem (A B : Matrix (Fin m) (Fin m) ℂ)
    (X X' : Marks m d → Fin 3 → ℂ)
    (Y Z Y' Z' : Marks m d → Fin m → ℂ)
    (v v' : Points m E → ℂ) (c : Marks m d → ℂ)
    (hc : ∀ p,c p≠0) (hx : ∀ p l,X p l=c p*X' p l)
    (hy : ∀ p,A.mulVec (Y' p)=Y p)
    (hz : ∀ p,B.mulVec (Z' p)=Z p)
    (hvy : ∀ p,A.mulVec (fun j => v' (p,.inl j))=fun j => v (p,.inl j))
    (hvz : ∀ p,B.mulVec (fun j => v' (p,.inr j))=fun j => v (p,.inr j))
    (F : Tensor (Fin m)) (hF : F∈MixedKer X Y Z v) :
    pull A B F ∈ MixedKer X' Y' Z' v' := by
  obtain ⟨ho,hr⟩ := (mem_iff X Y Z v F).mp hF
  apply (mem_iff X' Y' Z' v' _).mpr
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p a
    rw [pull_eval,hy,hz]
    exact ho.1 p a
  · intro p a
    rw [pull_eval,hz]
    have h := ho.2.1 p (A.mulVec a)
    have he : X p=fun l => c p*X' p l := funext (hx p)
    rw [he,eval_scale_first] at h
    exact (mul_eq_zero.mp h).resolve_left (hc p)
  · intro p a
    rw [pull_eval,hy]
    have h := ho.2.2 p (B.mulVec a)
    have he : X p=fun l => c p*X' p l := funext (hx p)
    rw [he,eval_scale_first] at h
    exact (mul_eq_zero.mp h).resolve_left (hc p)
  · intro p l
    have he := pull_eval A B F (EvenBorderWitness.unit l)
      (fun j => v' (p,.inl j)) (fun j => v' (p,.inr j))
    rw [hvy,hvz,EvenBorderWitness.eval_first,EvenBorderWitness.eval_first] at he
    exact he.trans (hr p l)

theorem mixed_corank (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Module.finrank ℂ (MixedKer X Y Z v)+(mixed X Y Z v).rank=3*m*m := by
  have h := ((mixed X Y Z v).transpose.mulVecLin).finrank_range_add_finrank_ker
  change (mixed X Y Z v).transpose.rank+Module.finrank ℂ (MixedKer X Y Z v)=
    Module.finrank ℂ (Cell m → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  simpa only [Nat.add_comm,Nat.mul_assoc] using h

/-- Invertible changes of long axes do not decrease the rank of the
literal mixed tangent. This uses finite-dimensional rank-nullity. -/
theorem rank_le_of_transport (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec)
    (X X' : Marks m d → Fin 3 → ℂ)
    (Y Z Y' Z' : Marks m d → Fin m → ℂ)
    (v v' : Points m E → ℂ) (c : Marks m d → ℂ)
    (hc : ∀ p,c p≠0) (hx : ∀ p l,X p l=c p*X' p l)
    (hy : ∀ p,A.mulVec (Y' p)=Y p)
    (hz : ∀ p,B.mulVec (Z' p)=Z p)
    (hvy : ∀ p,A.mulVec (fun j => v' (p,.inl j))=fun j => v (p,.inl j))
    (hvz : ∀ p,B.mulVec (fun j => v' (p,.inr j))=fun j => v (p,.inr j)) :
    (mixed X' Y' Z' v').rank≤(mixed X Y Z v).rank := by
  -- Pull sends the OLD kernel into the NEW kernel, giving the
  -- reverse rank inequality. The normalization theorem below uses
  -- the inverse direction of the same pull.
  let L : MixedKer X Y Z v →ₗ[ℂ] MixedKer X' Y' Z' v' :=
    ((pull A B).comp (MixedKer X Y Z v).subtype).codRestrict
      (MixedKer X' Y' Z' v') (fun F =>
        pull_mem A B X X' Y Z Y' Z' v v' c hc hx hy hz hvy hvz F.val F.property)
  have hinj : Function.Injective L := by
    intro F H he
    apply Subtype.ext
    apply pull_injective A B hA hB
    exact congrArg Subtype.val he
  have hdim : Module.finrank ℂ (MixedKer X Y Z v) ≤
      Module.finrank ℂ (MixedKer X' Y' Z' v') :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h₁ := mixed_corank X Y Z v
  have h₂ := mixed_corank X' Y' Z' v'
  omega

#print axioms mem_iff
#print axioms pull_eval
#print axioms pull_mem
#print axioms rank_le_of_transport

end ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates
