import ElevenRestrictedGraphFiber

namespace RectangularH3.ElevenCore

variable {A B : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

def planeGraph (L : A →ₗ[ℂ] B) : Submodule ℂ (A × B) :=
  (LinearMap.id.prod L).range

theorem planeGraph_of_frame
    (P : A →ₗ[ℂ] A) (N L : A →ₗ[ℂ] B)
    (hp : Function.Surjective P) (h : N = L.comp P) :
    (P.prod N).range = planeGraph L := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨P a, by simp [h, LinearMap.comp_apply]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨v,hv⟩ := hp a
    exact ⟨v, by simp [h, LinearMap.comp_apply,hv]⟩

theorem six_plane_graph_realization
    {V : Fin 6 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : Fin 6 → A →ₗ[ℂ] A)
    (N L : ∀ i, A →ₗ[ℂ] V i)
    (hp : ∀ i, Function.Surjective (P i))
    (h : ∀ i, N i = (L i).comp (P i)) :
    ∀ i, ((P i).prod (N i)).range = planeGraph (L i) := by
  intro i
  exact planeGraph_of_frame (P i) (N i) (L i) (hp i) (h i)

theorem six_plane_generic_selection
    {U T : Type*} [TopologicalSpace T] [Zero T]
    (good : Set U) (incidence : U → Prop)
    (target : T → ∀ i, Submodule ℂ (A × B))
    (frame : U → Fin 6 → A →ₗ[ℂ] (A × B))
    (G : Set T) (hd : Dense G)
    (hr : {t : T | ∃ u ∈ good, incidence u ∧
      ∀ i : Fin 6, (frame u i).range = target t i} ∈ 𝓝 (0 : T)) :
    ∃ t ∈ G, ∃ u ∈ good, incidence u ∧
      ∀ i : Fin 6, (frame u i).range = target t i := by
  obtain ⟨t,ht,hG⟩ := graph_fiber_meets_dense _ G hr hd
  exact ⟨t,hG,ht⟩

#print axioms six_plane_graph_realization
#print axioms six_plane_generic_selection
/-- Four graph planes span the ambient space whenever their three
differences from the first graph jointly span the vertical space. -/
theorem four_graph_planes_span
    (L : Fin 4 → A →ₗ[ℂ] B)
    (h : (⨆ i : Fin 4, (L i - L 0).range) = ⊤) :
    (⨆ i : Fin 4, planeGraph (L i)) = ⊤ := by
  classical
  let K := ⨆ i : Fin 4, planeGraph (L i)
  have hg : ∀ i : Fin 4, ∀ a : A, (a, L i a) ∈ K := by
    intro i a
    apply (le_iSup (fun i : Fin 4 => planeGraph (L i)) i)
    exact ⟨a, rfl⟩
  have hv : ∀ b : B, (0,b) ∈ K := by
    let J : B →ₗ[ℂ] (A × B) := (0 : B →ₗ[ℂ] A).prod LinearMap.id
    have hj : (⨆ i : Fin 4, (L i - L 0).range) ≤ K.comap J := by
      apply iSup_le
      intro i b hb
      obtain ⟨a,rfl⟩ := hb
      change (0, L i a - L 0 a) ∈ K
      have he := K.sub_mem (hg i a) (hg 0 a)
      simpa using he
    rw [h] at hj
    intro b
    exact hj (show b ∈ (⊤ : Submodule ℂ B) from trivial)
  apply top_unique
  intro z _
  rcases z with ⟨a,b⟩
  have he := K.add_mem (hg 0 a) (hv (b - L 0 a))
  simpa [add_comm, add_left_comm, add_assoc] using he

/-- Explicit coordinate witness for the four-plane condition.
Three blocks of width d cover every vertical coordinate when h ≤ 3*d. -/
theorem four_graph_coordinate_witness (d h : ℕ) (hh : h ≤ 3*d) :
    ∃ L : Fin 4 → (Fin d → ℂ) →ₗ[ℂ] (Fin h → ℂ),
      (⨆ i : Fin 4, planeGraph (L i)) = ⊤ := by
  classical
  let L : Fin 4 → (Fin d → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
    fun i =>
      { toFun := fun a j => if i.val*d ≤ j.val+d ∧ j.val+d < (i.val+1)*d
          then if hi : j.val % d < d then a ⟨j.val % d, hi⟩ else 0
          else 0
        map_add' := by
          intro a b
          ext j
          split <;> simp_all
        map_smul' := by
          intro c a
          ext j
          split <;> simp_all }
  refine ⟨L, four_graph_planes_span L ?_⟩
  let K := ⨆ i : Fin 4, (L i - L 0).range
  have hzero : L 0 = 0 := by
    ext a j
    simp [L]
  have hunit : ∀ j : Fin h, (Pi.single j (1 : ℂ)) ∈ K := by
    intro j
    have hd : 0 < d := by omega
    have hq : j.val / d < 3 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
    let i : Fin 4 := ⟨j.val / d + 1, by omega⟩
    let k : Fin d := ⟨j.val % d, Nat.mod_lt _ hd⟩
    apply (le_iSup (fun i : Fin 4 => (L i - L 0).range) i)
    refine ⟨Pi.single k 1, ?_⟩
    rw [hzero, sub_zero]
    ext t
    have hj := Nat.div_add_mod j.val d
    have ht := Nat.div_add_mod t.val d
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    split <;> split <;> simp_all [i,k,Fin.ext_iff] <;> omega
  apply top_unique
  intro z _
  have hz : z = ∑ j : Fin h, z j • Pi.single j (1 : ℂ) := by
    ext j
    simp [Pi.single_apply, Finset.sum_apply]
  rw [hz]
  exact K.sum_mem (fun j _ => K.smul_mem (z j) (hunit j))

/-- A fixed minor in the graph chart: columns are selected by the
quotient and remainder of each vertical coordinate. -/
def fourGraphMinor (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d)
    (L : Fin 6 → Fin h → Fin d → ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  fun j k =>
    L ⟨k.val / d + 1, by
      have hk : k.val / d < 3 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      omega⟩ j ⟨k.val % d, Nat.mod_lt _ hd⟩ -
    L 0 j ⟨k.val % d, Nat.mod_lt _ hd⟩

theorem fourGraphMinor_dense (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d) :
    Dense {L : Fin 6 → Fin h → Fin d → ℂ |
      (fourGraphMinor d h hd hh L).det ≠ 0} := by
  classical
  let w : Fin 6 → Fin h → Fin d → ℂ := fun i j k =>
    if i.val = j.val / d + 1 ∧ k.val = j.val % d then 1 else 0
  have hw : fourGraphMinor d h hd hh w = 1 := by
    ext j k
    have hj := Nat.div_add_mod j.val d
    have hk := Nat.div_add_mod k.val d
    by_cases he : j = k
    · subst k
      simp [fourGraphMinor, w, Matrix.one_apply]
    · have hn : ¬ (k.val / d = j.val / d ∧ k.val % d = j.val % d) := by
        intro ⟨h1,h2⟩
        apply he
        apply Fin.ext
        rw [← hj, ← hk, h1, h2]
      simp [fourGraphMinor, w, Matrix.one_apply, he, hn]
  apply dense_of_line_polynomial _ w (by rw [hw]; simp)
  intro L
  let M := fourGraphMinor d h hd hh L
  let W := fourGraphMinor d h hd hh w
  refine ⟨(M.map Polynomial.C + Polynomial.X • (W-M).map Polynomial.C).det, ?_⟩
  intro t
  change Polynomial.evalRingHom t _ = _
  rw [← RingHom.map_det]
  congr 1
  ext i j
  simp [M,W,fourGraphMinor,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  ring

/-- The selected columns of the difference maps span the vertical
space when the fixed minor is invertible. -/
theorem fourGraphMinor_spanning (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d)
    (L : Fin 6 → Fin h → Fin d → ℂ)
    (hn : (fourGraphMinor d h hd hh L).det ≠ 0) :
    (⨆ i : Fin 4, planeGraph
      ((L ⟨i.val, by omega⟩).mulVecLin)) = ⊤ := by
  classical
  let F : Fin 4 → (Fin d → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
    fun i => (L ⟨i.val, by omega⟩).mulVecLin
  apply four_graph_planes_span F
  let K := ⨆ i : Fin 4, (F i - F 0).range
  let M := fourGraphMinor d h hd hh L
  have hc : ∀ k : Fin h, (fun j => M j k) ∈ K := by
    intro k
    have hk : k.val / d < 3 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
    let i : Fin 4 := ⟨k.val / d + 1, by omega⟩
    let l : Fin d := ⟨k.val % d, Nat.mod_lt _ hd⟩
    apply (le_iSup (fun i : Fin 4 => (F i - F 0).range) i)
    refine ⟨Pi.single l 1, ?_⟩
    ext j
    simp [F, M, fourGraphMinor, i, l, Matrix.mulVecLin,
      Matrix.mulVec, dotProduct, Pi.single_apply]
  apply top_unique
  intro z _
  let w := M⁻¹.mulVec z
  have hw : M.mulVec w = z := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
  have he : M.mulVec w = ∑ k : Fin h, w k • (fun j => M j k) := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← hw, he]
  exact K.sum_mem (fun k _ => K.smul_mem (w k) (hc k))

theorem fourGraph_spanning_dense (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d) :
    Dense {L : Fin 6 → Fin h → Fin d → ℂ |
      (⨆ i : Fin 4, planeGraph ((L ⟨i.val, by omega⟩).mulVecLin)) = ⊤} :=
  (fourGraphMinor_dense d h hd hh).mono
    (fun L hL => fourGraphMinor_spanning d h hd hh L hL)

/-- Select a realizable six-plane record with its first four row
images spanning the entire quotient. -/
theorem six_plane_selection_four_spanning
    {U : Type*} (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d)
    (good : Set U) (incidence : U → Prop)
    (frame : U → Fin 6 → (Fin d → ℂ) →ₗ[ℂ]
      ((Fin d → ℂ) × (Fin h → ℂ)))
    (hr : {L : Fin 6 → Fin h → Fin d → ℂ |
      ∃ u ∈ good, incidence u ∧ ∀ i : Fin 6,
        (frame u i).range = planeGraph (L i).mulVecLin} ∈
      𝓝 (0 : Fin 6 → Fin h → Fin d → ℂ)) :
    ∃ u ∈ good, incidence u ∧
      (⨆ i : Fin 4, (frame u ⟨i.val, by omega⟩).range) = ⊤ := by
  classical
  let G : Set (Fin 6 → Fin h → Fin d → ℂ) :=
    {L | (⨆ i : Fin 4, planeGraph ((L ⟨i.val, by omega⟩).mulVecLin)) = ⊤}
  obtain ⟨L,hL,u,hu,hi,hframe⟩ :=
    six_plane_generic_selection good incidence
      (fun L i => planeGraph (L i).mulVecLin) frame G
      (fourGraph_spanning_dense d h hd hh) hr
  refine ⟨u,hu,hi,?_⟩
  have he : (⨆ i : Fin 4, (frame u ⟨i.val, by omega⟩).range) =
      (⨆ i : Fin 4, planeGraph ((L ⟨i.val, by omega⟩).mulVecLin)) := by
    congr 1
    funext i
    exact hframe _
  exact he.trans hL

end RectangularH3.ElevenCore
