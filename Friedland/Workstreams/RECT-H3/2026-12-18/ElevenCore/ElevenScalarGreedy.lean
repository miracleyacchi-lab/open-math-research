import ElevenScalarLocalBasis
import ElevenLiftSlots

namespace RectangularH3.ElevenCore

/-- SECOND §3.1: each spare's product family spans its restricted
kernel. As long as the common kernel is not contained in the current
span, any spare with unused capacity supplies a new product. -/
theorem scalar_greedy_step
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K0 : Submodule ℂ W) (K : Fin 3 → Submodule ℂ W)
    (P : Fin 3 → Set W)
    (hP : ∀ r, Submodule.span ℂ (P r) = K r)
    (h0 : ∀ r, K0 ≤ K r)
    (M : Submodule ℂ W) (hm : ¬ K0 ≤ M)
    (T : ℕ) (n : Fin 3 → ℕ)
    (hn : ∑ r, n r < 3*T) :
    ∃ r : Fin 3, n r < T ∧ ∃ v ∈ P r, v ∉ M := by
  classical
  have hr : ∃ r : Fin 3, n r < T := by
    by_contra h
    push_neg at h
    have hh : (∑ r : Fin 3, T) ≤ ∑ r, n r :=
      Finset.sum_le_sum (fun r _ => h r)
    simp at hh
    omega
  obtain ⟨r,hr⟩ := hr
  refine ⟨r,hr,?_⟩
  by_contra h
  push_neg at h
  apply hm
  apply (h0 r).trans
  rw [← hP r]
  exact Submodule.span_le.mpr h

/-- The exact capacity margin after the initial six projections per
spare and before the last of the 29 common-kernel increments. -/
theorem scalar_greedy_capacity (b q : ℕ) (hb : 70 ≤ b) (hq : q < 29)
    (n : Fin 3 → ℕ) (hn : ∑ r, n r = 18+q) :
    ∑ r, n r < 3*((b-6)/4) := by
  rw [hn]
  have h := (fourSlots_capacity b hb).2.2
  omega

/-- Extend the initial 24-dimensional span to dimension 53, retaining
the per-row capacities. The common kernel has dimension 35 and its
intersection with the initial span has dimension six. The dimension
obstruction follows directly from the submodule dimension formula. -/
theorem scalar_greedy_extend
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (K0 : Submodule ℂ W) (K : Fin 3 → Submodule ℂ W)
    (P : Fin 3 → Set W)
    (hP : ∀ r, Submodule.span ℂ (P r) = K r)
    (h0 : ∀ r, K0 ≤ K r)
    (M0 : Submodule ℂ W) (T : ℕ) (hT : 47 ≤ 3*T) (h6 : 6 ≤ T)
    (psi0 : (Fin 8 → Fin 6 → ℂ) →ₗ[ℂ] (Fin 13 → ℂ))
    (hpsi0 : Function.Surjective psi0)
    (e0 : psi0.ker ≃ₗ[ℂ] K0)
    (Q : W →ₗ[ℂ] (Fin 3 → Fin 6 → ℂ))
    (hK : Q.ker = K0)
    (hM : Module.finrank ℂ M0 = 24)
    (hQ : Function.Surjective (Q.comp M0.subtype)) :
    ∀ q : ℕ, q ≤ 29 →
      ∃ L : List (Fin 3 × W),
        L.length = q ∧
        (∀ p ∈ L, p.2 ∈ P p.1) ∧
        (∀ r : Fin 3, 6 + (L.filter (fun p => p.1 == r)).length ≤ T) ∧
        Module.finrank ℂ (M0 ⊔ Submodule.span ℂ
          (Set.range Prod.snd ∩ {v | ∃ r, (r,v) ∈ L})) =
          Module.finrank ℂ M0 + q := by
  classical
  have hK0 : Module.finrank ℂ K0 = 35 := by
    have hr : Module.finrank ℂ psi0.range = 13 := by
      rw [LinearMap.range_eq_top.mpr hpsi0, finrank_top]
      simp
    have hd := LinearMap.finrank_range_add_finrank_ker psi0
    have hdom : Module.finrank ℂ (Fin 8 → Fin 6 → ℂ) = 48 := by simp
    have he := e0.finrank_eq
    omega
  have hinter : Module.finrank ℂ (M0 ⊓ K0) = 6 := by
    let f := Q.comp M0.subtype
    have hr : Module.finrank ℂ f.range = 18 := by
      rw [LinearMap.range_eq_top.mpr hQ, finrank_top]
      simp
    have hd := LinearMap.finrank_range_add_finrank_ker f
    have hk : Module.finrank ℂ f.ker = 6 := by omega
    have he : f.ker.map M0.subtype = M0 ⊓ K0 := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v.property, by rw [← hK]; exact hv⟩
      · rintro ⟨hm,hk⟩
        refine ⟨⟨w,hm⟩,?_,rfl⟩
        rw [← hK] at hk
        exact hk
    rw [← he, Submodule.finrank_map_eq_of_injective M0.subtype_injective]
    exact hk
  have hobs (M : Submodule ℂ W) (hm : M0 ≤ M)
      (hd : Module.finrank ℂ M < Module.finrank ℂ M0 + 29) :
      ¬ K0 ≤ M := by
    intro hk
    have hle := Submodule.finrank_mono (sup_le hm hk)
    have he := Submodule.finrank_sup_add_finrank_inf M0 K0
    rw [hK0, hinter] at he
    omega
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨[],rfl,by simp,by simpa using fun _ : Fin 3 => h6,?_⟩
    simp
  | succ q ih =>
    intro hq
    obtain ⟨L,hl,hmem,hcap,hd⟩ := ih (by omega)
    let M := M0 ⊔ Submodule.span ℂ
      (Set.range (Prod.snd : Fin 3 × W → W) ∩ {v | ∃ r, (r,v) ∈ L})
    let n : Fin 3 → ℕ := fun r => 6 + (L.filter (fun p => p.1 == r)).length
    have hn : ∑ r, n r = 18 + q := by
      have hcount : ∑ r : Fin 3, (L.filter (fun p => p.1 == r)).length = L.length := by
        induction L with
        | nil => simp
        | cons p l ih =>
          simp only [List.filter_cons]
          simp [Finset.sum_add_distrib, ih, List.length_cons, Finset.sum_ite_eq']
      simp [n,Finset.sum_add_distrib,hcount,hl]
    obtain ⟨r,hr,v,hv,hout⟩ := scalar_greedy_step K0 K P hP h0 M
      (hobs M le_sup_left (by change Module.finrank ℂ M < _; rw [show Module.finrank ℂ M = _ from hd]; omega))
      T n (by omega)
    refine ⟨(r,v)::L,by simp [hl],?_,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with he | he
      · simpa [he] using hv
      · exact hmem p he
    · intro s
      by_cases he : r = s
      · subst s
        simpa [n] using hr
      · simpa [he] using hcap s
    · have he : (Set.range (Prod.snd : Fin 3 × W → W) ∩
          {w | ∃ s, (s,w) ∈ (r,v)::L}) =
          insert v (Set.range (Prod.snd : Fin 3 × W → W) ∩
            {w | ∃ s, (s,w) ∈ L}) := by
        ext w
        simp [List.mem_cons, Prod.mk.injEq, and_or_left]
      rw [he,Submodule.span_insert]
      rw [sup_left_comm, ← sup_assoc]
      have hdim := Submodule.finrank_sup_add_finrank_inf M (ℂ ∙ v)
      have hi : M ⊓ (ℂ ∙ v) = ⊥ :=
        Submodule.disjoint_iff_inf_le.mp (Submodule.disjoint_span_singleton.mpr hout) |> le_antisymm · bot_le
      have hv0 : v ≠ 0 := fun e => hout (e ▸ M.zero_mem)
      rw [hi,finrank_bot,finrank_span_singleton hv0] at hdim
      change Module.finrank ℂ (M ⊔ (ℂ ∙ v)) = _
      change Module.finrank ℂ M = _ at hd
      omega

end RectangularH3.ElevenCore
