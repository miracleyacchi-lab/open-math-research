import PaperSmallSlotInterpolate67
import PaperSmallCoreProjection67
open scoped BigOperators Polynomial
namespace RectangularH3.Paper.SmallSeam

section
variable {Y V D : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

def coreRow67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) (i : Fin 6) :
    Y →ₗ[ℂ] (V × D) :=
  (A i+slotInc67 S Δ i).prod (Fin.cases 0 (fun _ => P) i)

noncomputable def coreAt67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (x : ℕ → ℂ) (y : Y) : V × D :=
  ∑ i : Fin 6,x i.val • coreRow67 A P S Δ i y

theorem coreAt_fst67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (x : ℕ → ℂ) (y : Y) :
    (coreAt67 A P S Δ x y).1=∑ i : Fin 6,x i.val • (A i+slotInc67 S Δ i) y := by
  change (LinearMap.fst ℂ V D) (∑ i : Fin 6,x i.val • coreRow67 A P S Δ i y)=_
  rw [map_sum]
  simp only [map_smul,LinearMap.fst_apply,coreRow67,LinearMap.prod_apply,Function.prod]

theorem coreAt_snd67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (x : ℕ → ℂ) (y : Y) : (coreAt67 A P S Δ x y).2=alphaCoeff x 5 • P y := by
  change (LinearMap.snd ℂ V D) (∑ i : Fin 6,x i.val • coreRow67 A P S Δ i y)=_
  rw [map_sum,Fin.sum_univ_succ]
  simp only [map_smul,LinearMap.snd_apply,coreRow67,LinearMap.prod_apply,
    Fin.cases_zero,Fin.cases_succ,Function.prod,LinearMap.zero_apply,smul_zero,zero_add,Fin.val_succ]
  change (∑ i : Fin 5,x (i.val+1) • P y)=(∑ i : Fin 5,x (i.val+1)) • P y
  rw [Finset.sum_smul]

theorem coreRow_agree67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (hA : ∀ y, P y=0 → A 0 y=A 1 y) {y : Y} (hy : P y=0) :
    coreRow67 A P S Δ 0 y=coreRow67 A P S Δ 1 y := by
  apply Prod.ext
  · change (A 0+slotInc67 S Δ 0) y=(A 1+slotInc67 S Δ 1) y
    rw [LinearMap.add_apply,LinearMap.add_apply,slotInc67_zero,hA y hy]
  · exact hy.symm

theorem coreRow_stays67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (U : Fin 5 → Submodule ℂ (V × D))
    (hA : ∀ i y, (A i.succ y,P y) ∈ U i)
    (hS : ∀ i (z : S i), ((z : V),(0 : D)) ∈ U i) (i : Fin 5) (y : Y) :
    coreRow67 A P S Δ i.succ y ∈ U i := by
  change (A i.succ y+(Δ i y : V),P y) ∈ U i
  simpa only [Prod.mk_add_mk,add_zero] using (U i).add_mem (hA i y) (hS i (Δ i y))
end

abbrev JointCoreIdx67 (J I : Type*) := Sum (Fin 20 × J) (Fin 20 × I)
section
variable {Y J I : Type*} [AddCommGroup Y] [Module ℂ Y]

noncomputable def jointCoreRecords67 (A : Fin 6 → Y →ₗ[ℂ] (J → ℂ))
    (P : Y →ₗ[ℂ] (I → ℂ)) (S : Fin 5 → Submodule ℂ (J → ℂ)) (m : Moves) :
    Set (JointCoreIdx67 J I → ℂ) :=
  {r | ∃ v : Fin 20 → Y, LinearIndependent ℂ v ∧
    ∃ Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i,
    r=Sum.elim (fun k => (coreAt67 A P S Δ (liveX m k.1) (v k.1)).1 k.2)
      (fun k => (coreAt67 A P S Δ (liveX m k.1) (v k.1)).2 k.2)}

theorem jointCore_arcs67 (A : Fin 6 → Y →ₗ[ℂ] (J → ℂ))
    (P : Y →ₗ[ℂ] (I → ℂ)) (hP : Function.Surjective P)
    (S : Fin 5 → Submodule ℂ (J → ℂ)) (hS : (⨆ i,S i)=⊤)
    (m : Moves) (hm : SlotGood m) (seed : Fin 20 → Y) (hseed : LinearIndependent ℂ seed) :
    PaperDominance57.ArcDirections (jointCoreRecords67 A P S m)
      (Sum.elim 0 (fun k => alphaCoeff (liveX m k.1) 5 * (P (seed k.1)) k.2)) := by
  intro u
  let μ : Fin 20 → ℂ := fun j => alphaCoeff (liveX m j) 5
  have hμ (j : Fin 20) : μ j≠0 := hm.2 j 5
  obtain ⟨q,d,hd,hq,hs⟩ := weightedCoreD_arcs67 P hP μ hμ seed hseed
    (fun k => u (Sum.inr k))
  refine ⟨Sum.elim (fun k => d*Polynomial.C (u (Sum.inl k))) q,d,hd,?_,?_⟩
  · intro k
    rcases k with k|k
    · change (d*Polynomial.C (u (Sum.inl k))).eval 0=_
      rw [Polynomial.eval_mul,hd,Polynomial.eval_C,one_mul]
    · exact hq k
  · intro t ht
    obtain ⟨v,hi,hv⟩ := hs t ht
    let z : Fin 20 → J → ℂ := fun j k => t * u (Sum.inl (j,k))
    obtain ⟨Δ,hΔ⟩ := prescribe_coreV67 S hS m hm hi A z
    refine ⟨v,hi,Δ,?_⟩
    funext k
    rcases k with k|k
    · change (t/d.eval t)*(d*Polynomial.C (u (Sum.inl k))).eval t+0 =
        (coreAt67 A P S Δ (liveX m k.1) (v k.1)).1 k.2
      rw [coreAt_fst67,hΔ,add_zero,Polynomial.eval_mul,Polynomial.eval_C,
        ← mul_assoc,div_mul_cancel₀ _ ht]
    · change (t/d.eval t)*(q k).eval t+μ k.1*(P (seed k.1)) k.2 =
        (coreAt67 A P S Δ (liveX m k.1) (v k.1)).2 k.2
      rw [coreAt_snd67]
      exact congrFun hv k

theorem jointCore_dominant67 (A : Fin 6 → Y →ₗ[ℂ] (J → ℂ))
    (P : Y →ₗ[ℂ] (I → ℂ)) (hP : Function.Surjective P)
    (S : Fin 5 → Submodule ℂ (J → ℂ)) (hS : (⨆ i,S i)=⊤)
    (m : Moves) (hm : SlotGood m) (seed : Fin 20 → Y) (hseed : LinearIndependent ℂ seed)
    (f : MvPolynomial (JointCoreIdx67 J I) ℂ) (hf : f≠0) :
    ∃ z ∈ jointCoreRecords67 A P S m, MvPolynomial.eval z f≠0 :=
  PaperDominance57.separates (jointCore_arcs67 A P hP S hS m hm seed hseed) f hf
end
#print axioms coreRow_agree67
#print axioms coreRow_stays67
#print axioms jointCore_dominant67
end RectangularH3.Paper.SmallSeam
