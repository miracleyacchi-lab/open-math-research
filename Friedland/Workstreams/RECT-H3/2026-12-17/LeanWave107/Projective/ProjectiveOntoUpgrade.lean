import ProjectiveAnnihilator
/-! PROJECTIVE_RECORD §§3–4. Upgrade the existing NoList witness to one
with a surjective receiving block, without any new genericity assumption. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H J D L : Type*} [Field K] [Fintype H] [Fintype D] [Fintype L]
  {A P T B U : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]

/-- If the receiving block has a nonzero left kernel, the original
NoList test already forces vanishing via the tail equations alone.
One tensor component at a time is lifted into that left kernel. -/
theorem noList_replace_singular
    (F G : Matrix D (Option H ⊕ L) K)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hn : NoList (pullFrame F aa tt) x aa tt w)
    (hf : ¬ Function.Surjective F.mulVec) : NoList (pullFrame G aa tt) x aa tt w := by
  classical
  have hi : ¬ Function.Injective Fᵀ.mulVec := by
    intro hh
    apply hf
    simpa only [transpose_transpose] using
      (Contact.mulVec_injective_iff_transpose_surjective Fᵀ).mp hh
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨a,b,hab,hne⟩ := hi
  let μ := a-b
  have hμ : Fᵀ *ᵥ μ = 0 := by rw [show μ=a-b from rfl,mulVec_sub,hab,sub_self]
  have hμ' : ∃ i, μ i ≠ 0 := by
    by_contra! hz
    exact hne (sub_eq_zero.mp (funext hz))
  obtain ⟨i,hi⟩ := hμ'
  have ker (j : J) (t : Charts A P T B j) :
      ∑ d, μ d * pullFrame F aa tt j d t = 0 := by
    simpa only [mulVec_apply_eq_sum,transpose_apply,Pi.zero_apply,pullFrame,of_apply,mul_comm]
      using congrFun hμ (Equiv.sumCongr (aa j) (tt j) t)
  intro v s y _ hs hy
  have kill (r : D) :
      (∀ j u, v j u r = 0) ∧ ∀ l h, y l r h = 0 := by
    let V (j : J) (u : U j ⊕ B j) (d : D) := v j u r * μ d
    let Y (l : L) (d : D) (h : H) := y l r h * μ d
    have hv (j : J) (u : U j ⊕ B j) :
        ∑ d, V j u d * (pullFrame F aa tt j *ᵥ x j u) d = 0 := by
      have hk : μ ᵥ* (pullFrame F aa tt j) = 0 := funext (ker j)
      dsimp only [V]
      simp only [mul_assoc,← Finset.mul_sum]
      change v j u r * (μ ⬝ᵥ ((pullFrame F aa tt j) *ᵥ x j u)) = 0
      rw [dotProduct_mulVec,hk,zero_dotProduct,mul_zero]
    have hA (j : J) (z : A j ⊕ P j) :
        phi (pullFrame F aa tt j) (x j) (V j) (.inr z) = 0 := by
      simp only [phi,Sum.elim_inr,V,← mul_assoc,← Finset.sum_mul]
      simp only [mul_assoc,← Finset.mul_sum,ker,mul_zero]
    have hT (j : J) (t : T j ⊕ B j) (d : D) :
        phi (pullFrame F aa tt j) (x j) (V j) (.inl (t,d)) =
          ∑ h, w j h * Y (tt j t) d h := by
      simpa only [phi,Sum.elim_inl,V,Y,← mul_assoc,← Finset.sum_mul] using
        congrArg (· * μ d) (hy j t r)
    obtain ⟨hv0,_,hy0⟩ := hn V 0 Y hv (fun j z _ _ => by simp [hA]) hT
    constructor
    · intro j u
      have hz : v j u r * μ i = 0 := congrFun (congrFun (congrFun hv0 j) u) i
      exact (mul_eq_zero.mp hz).resolve_right hi
    · intro l h
      have hz : y l r h * μ i = 0 := congrFun (congrFun (congrFun hy0 l) i) h
      exact (mul_eq_zero.mp hz).resolve_right hi
  have hv0 : v = 0 := funext fun j => funext fun u => funext fun d => (kill d).1 j u
  have hy0 : y = 0 := funext fun l => funext fun d => funext fun h => (kill d).2 l h
  refine ⟨hv0,?_,hy0⟩
  apply (hn 0 s 0 (by simp) _ (by simp [phi])).2.1
  intro j z h hz
  simpa [phi,hv0] using hs j z h hz

theorem noList_onto_upgrade
    (F : Matrix D (Option H ⊕ L) K)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hn : NoList (pullFrame F aa tt) x aa tt w)
    (hd : Fintype.card D ≤ Fintype.card (Option H ⊕ L)) :
    ∃ G : Matrix D (Option H ⊕ L) K,
      Function.Surjective G.mulVec ∧ NoList (pullFrame G aa tt) x aa tt w := by
  classical
  by_cases hf : Function.Surjective F.mulVec
  · exact ⟨F,hf,hn⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  let G : Matrix D (Option H ⊕ L) K := of fun d j => if e d = j then 1 else 0
  refine ⟨G,?_,noList_replace_singular F G x aa tt w hn hf⟩
  intro y
  refine ⟨Function.extend e y 0,?_⟩
  funext d
  simp [G,mulVec_apply_eq_sum,e.injective.extend_apply]

#print axioms noList_onto_upgrade
end
end RectangularH3.Projective
