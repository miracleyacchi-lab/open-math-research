import CoreFanSpareExtension195

/-! Completing the private slots is not the same as unconstrained linear
extension. Set the quotient to zero on each *actual* added basis vector. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

universe u

variable {V : Type u} {K Q I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q]

theorem linearMap_complete_zero197 (v : I → V) (hv : LinearIndependent K v)
    (want : I → Q) :
    ∃ (J : Type u) (B : Basis J K V) (e : I ↪ J)
      (F : V →ₗ[K] Q),
      (∀ i, B (e i) = v i) ∧ (∀ i, F (v i) = want i) ∧
      ∀ j, j ∉ Set.range e → F (B j) = 0 := by
  classical
  let s := Set.range v
  let hv' : LinearIndepOn K id s := hv.linearIndepOn_id
  let J := hv'.extend (Set.subset_univ s)
  let B := Basis.extend hv'
  let ex (i : I) : J := ⟨v i,hv'.subset_extend _ ⟨i,rfl⟩⟩
  let e : I ↪ J := ⟨ex,fun _ _ h => hv.injective (congrArg Subtype.val h)⟩
  let target (j : J) := if h : j ∈ Set.range e then want (Classical.choose h) else 0
  let F := B.constr K target
  have hb (i : I) : B (e i) = v i := Basis.extend_apply_self hv' _
  have hit (j : J) : F (B j) = target j := B.constr_basis K target j
  refine ⟨J,B,e,F,hb,?_,?_⟩
  · intro i
    rw [←hb i,hit]
    have hm : e i ∈ Set.range e := ⟨i,rfl⟩
    simp only [target,dif_pos hm]
    exact congrArg want (e.injective (Classical.choose_spec hm))
  · intro j hj
    rw [hit]
    exact dif_neg hj

theorem spareRow_private_independent197 {S B : Type*} [DecidableEq S]
    (A : I ↪ S × B) (raw : I × B → ℂ)
    (hi : LinearIndependent ℂ (supportedPrivate195 A raw)) (s : S) :
    LinearIndependent ℂ (fun i : {i : I // (A i).1=s} => fun b => raw (i,b)) := by
  apply LinearIndependent.of_comp (privateRowInclude195 s)
  have he : (privateRowInclude195 s : (B → ℂ) →ₗ[ℂ] (S × B → ℂ)) ∘
      (fun i : {i : I // (A i).1=s} => fun b => raw (i.val,b)) =
      (supportedPrivate195 A raw ∘ fun i : {i : I // (A i).1=s} => i.val) := by
    funext i q
    change (if s=q.1 then raw (i.val,q.2) else 0) =
      (if (A i.val).1=q.1 then raw (i.val,q.2) else 0)
    rw [i.property]
  rw [he]
  exact hi.comp _ Subtype.val_injective

theorem spareMaps_complete_zero197 {S : Type*} {B : Type u} [DecidableEq S]
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (A : I ↪ S × B) (raw : I × B → ℂ)
    (hi : LinearIndependent ℂ (supportedPrivate195 A raw)) (want : I → Q) (s : S) :
    ∃ (J : Type u) (E : Basis J ℂ (B → ℂ))
      (e : {i : I // (A i).1=s} ↪ J)
      (F : (B → ℂ) →ₗ[ℂ] Q),
      (∀ i, E (e i) = (fun b => raw (i.val,b))) ∧
      (∀ i : {i : I // (A i).1=s}, F (fun b => raw (i.val,b)) = want i.val) ∧
      ∀ j, j ∉ Set.range e → F (E j) = 0 :=
  linearMap_complete_zero197 _ (spareRow_private_independent197 A raw hi s) (fun i => want i.val)

#print axioms spareMaps_complete_zero197
end RectangularH3.FortyEight.SmallWide
