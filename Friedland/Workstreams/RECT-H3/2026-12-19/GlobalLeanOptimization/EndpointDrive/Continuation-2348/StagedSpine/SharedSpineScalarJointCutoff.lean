import SharedSpineFullMultibatchLeading
import SharedSpineFullMultibatchScalarNormal

namespace RectangularH3.SharedSpine
open Module LinearMap

/-- FULL_MULTIBATCH §3 (5),(6) solved jointly for every literal ordinary
scalar column. The old H_i frame is split into retained K_i columns and the
exact complement indexed by omitted own-row labels. -/
theorem scalar_full_actual_cutoff_and_cross_lifts
    {K Y U I J A : Type} [Field K] [Infinite K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A]
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I) (lam : J → K)
    (H : ∀ j : J, (A ⊕ {l : I // l ≠ owner j}) → Dual K U)
    (tail : J → J → A → K)
    (hJoint : ∀ (j : J) (l : I), l ≠ owner j →
      LinearIndependent K (Sum.elim (fun t => (H j t).comp F₀)
        (fun (t : {i : J // owner i = l} × A) => (H t.1.val (.inl t.2)).comp F₀))) :
    ∃ (mu : J → I → K) (v : J → I → Y),
      (∀ j l, l ≠ owner j → ∀ i, mu j l ≠ lam i) ∧
      (∀ (j : J) (l : {l : I // l ≠ owner j}) (a : A),
        H j (.inl a) (F l.val (v j l.val) - mu j l.val • F₀ (v j l.val)) = 0) ∧
      (∀ (j : J) (l m : {l : I // l ≠ owner j}),
        H j (.inr m) (F l.val (v j l.val) - mu j l.val • F₀ (v j l.val)) =
          if m = l then 1 else 0) ∧
      ∀ (i j : J) (a : A), owner i ≠ owner j →
        H i (.inl a) (F₀ (v j (owner i))) = tail i j a := by
  classical
  have hStep (j : J) (l : {l : I // l ≠ owner j}) :
      ∃ m : K, ∃ v : Y, (∀ i, m ≠ lam i) ∧
        (∀ a : A, H j (.inl a) (F l.val v - m • F₀ v) = 0) ∧
        (∀ a : {l : I // l ≠ owner j},
          H j (.inr a) (F l.val v - m • F₀ v) = if a = l then 1 else 0) ∧
        ∀ (i : {i : J // owner i = l.val}) (a : A), H i.val (.inl a) (F₀ v) = tail i.val j a := by
    let V₁ := A ⊕ {l : I // l ≠ owner j}
    let V₂ := {i : J // owner i = l.val} × A
    let own : U →ₗ[K] (V₁ → K) := LinearMap.pi (H j)
    let cr : Y →ₗ[K] (V₂ → K) := LinearMap.pi fun t => (H t.1.val (.inl t.2)).comp F₀
    let a : V₁ → K := Sum.elim (fun _ => 0) fun m => if m = l then 1 else 0
    let b : V₂ → K := fun t => tail t.1.val j t.2
    have honto : Function.Surjective ((own.comp F₀).prod cr) := by
      rintro ⟨a',b'⟩
      obtain ⟨v,hv⟩ := fullMultibatch_joint_evaluation_surj _ (hJoint j l.val l.property)
        (Sum.elim a' b')
      refine ⟨v,Prod.ext ?_ ?_⟩
      · funext t
        exact congrFun hv (.inl t)
      · funext t
        exact congrFun hv (.inr t)
    obtain ⟨m,v,col,hPole,hCol,hA,hB⟩ := fullMultibatch_scalar_actual_lift
      j F₀ (F l.val) own cr (Set.range lam) (Set.finite_range lam) a b honto
    rw [hCol] at hA
    refine ⟨m,v,fun i hi => hPole ⟨i,hi.symm⟩,?_,?_,?_⟩
    · intro t
      exact congrFun hA (.inl t)
    · intro t
      exact congrFun hA (.inr t)
    · intro i t
      exact congrFun hB (i,t)
  choose mu v hm hv0 hv1 hvc using hStep
  let m (j : J) (l : I) : K := if h : l ≠ owner j then mu j ⟨l,h⟩ else 0
  let u (j : J) (l : I) : Y := if h : l ≠ owner j then v j ⟨l,h⟩ else 0
  refine ⟨m,u,?_,?_,?_,?_⟩
  · intro j l hl i
    simpa only [m,dif_pos hl] using hm j ⟨l,hl⟩ i
  · intro j l a
    simpa only [m,u,dif_pos l.property] using hv0 j l a
  · intro j l l' 
    simpa only [m,u,dif_pos l.property] using hv1 j l l'
  · intro i j a hij
    simpa only [u,dif_pos hij] using hvc j ⟨owner i,hij⟩ ⟨i,rfl⟩ a

#print axioms scalar_full_actual_cutoff_and_cross_lifts
end RectangularH3.SharedSpine
