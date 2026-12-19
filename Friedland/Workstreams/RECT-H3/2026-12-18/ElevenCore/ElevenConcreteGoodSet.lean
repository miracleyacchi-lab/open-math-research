import ElevenMatrixInverseWitness

namespace RectangularH3.ElevenCore
open scoped Topology BigOperators

abbrev CoreState (B H r : ℕ) :=
  Matrix (Fin H) (Fin (8*B)) ℂ ×
    ((Fin r → Fin 8 → ℂ) × (Fin r → Fin B → ℂ))

def coreProductMatrix (B H r : ℕ) (u : CoreState B H r) :
    Matrix (Fin (8*B)) (Fin r) ℂ :=
  fun k j => u.2.1 j ⟨k.val / B, by
    have hb : 0 < B := by
      by_contra hn
      have : B = 0 := by omega
      simp [this] at k
    exact (Nat.div_lt_iff_lt_mul hb).2 (by omega)⟩ *
    u.2.2 j ⟨k.val % B, Nat.mod_lt _ (by
      by_contra hn
      have : B = 0 := by omega
      simp [this] at k)⟩

def coreMarkedMatrix (B H r : ℕ) (u : CoreState B H r)
    (i : Fin 6) : Matrix (Fin H) (Fin B) ℂ :=
  fun j k => u.1 j ⟨i.val*B+k.val, by
    have hi : i.val < 6 := i.isLt
    have hk : k.val < B := k.isLt
    nlinarith⟩

theorem coreProductMatrix_continuous (B H r : ℕ) :
    Continuous (coreProductMatrix B H r) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro j
  unfold coreProductMatrix
  fun_prop

theorem coreMarkedMatrix_continuous (B H r : ℕ) (i : Fin 6) :
    Continuous (fun u : CoreState B H r => coreMarkedMatrix B H r u i) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  unfold coreMarkedMatrix
  fun_prop

def coreGood (B H r : ℕ) : Set (CoreState B H r) :=
  {u | Function.Surjective u.1.mulVec ∧
    Function.Injective (coreProductMatrix B H r u).mulVec ∧
    ∀ i : Fin 6, Function.Injective (coreMarkedMatrix B H r u i).mulVec}

theorem coreGood_mem_nhds (B H r : ℕ) (u : CoreState B H r)
    (hu : u ∈ coreGood B H r) :
    coreGood B H r ∈ 𝓝 u := by
  classical
  obtain ⟨hF,hp,hm⟩ := hu
  have h1 := matrix_rank_open_at_surjective u
    (fun v : CoreState B H r => v.1) continuous_fst hF
  have h2 := matrix_rank_open_at_injective u
    (coreProductMatrix B H r) (coreProductMatrix_continuous B H r) hp
  have h3 (i : Fin 6) := matrix_rank_open_at_injective u
    (fun v => coreMarkedMatrix B H r v i)
    (coreMarkedMatrix_continuous B H r i) (hm i)
  have h4 : (⋂ i : Fin 6, {v : CoreState B H r |
      Function.Injective (coreMarkedMatrix B H r v i).mulVec}) ∈ 𝓝 u :=
    Filter.iInter_mem.mpr h3
  filter_upwards [h1,h2,h4] with v hv1 hv2 hv3
  exact ⟨hv1,hv2,fun i => Set.mem_iInter.mp hv3 i⟩

#print axioms coreGood_mem_nhds
end RectangularH3.ElevenCore
