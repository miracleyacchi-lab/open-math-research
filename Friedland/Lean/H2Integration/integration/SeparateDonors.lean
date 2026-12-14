import PowerTransfer

/-! Separate every additional label from the common third pole.
The first two poles, all right nodes and all left data remain fixed. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments Spectral Filter PoleFinitePerturbation
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
variable {A G B L J : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
    [DecidableEq B] [DecidableEq L] [DecidableEq G] [Fintype J]

def mergeLeft (M : Fin 2 ⊕ J → G → A → ℂ) : Fin 3 → G → A → ℂ :=
  ![M (.inl 0), M (.inl 1), fun g a => ∑ j : J,M (.inr j) g a]

def kernelEntry (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (w : ℂ) (b : B) (l : L) : ℂ :=
  (projection lengths 0 V *
    diagonal (fun n : Nodes B L => (nodes x z n-w)⁻¹) *
    columns lengths 0 (nodes x z) (weights beta))
      ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩

def selectedSum (M : Fin 2 ⊕ J → G → A → ℂ)
    (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ J → ℂ) :
    Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i, M i q.1 p.1 * kernelEntry beta x z V (u i) q.2 p.2

omit [Fintype A] [Fintype G] [DecidableEq G] in
theorem merged (M : Fin 2 ⊕ J → G → A → ℂ)
    (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (lam : Fin 3 → ℂ) :
    selectedSum M beta x z V (Sum.elim (fun i : Fin 2 => lam i.castSucc) (fun _ => lam 2)) =
    Matrix.of (fun (q : G × B) (p : A × L) =>
      ∑ i : Fin 3,mergeLeft M i q.1 p.1 * kernelEntry beta x z V (lam i) q.2 p.2) := by
  ext q p
  simp [selectedSum,Fintype.sum_sum_type,Fin.sum_univ_succ,
    mergeLeft,Finset.sum_mul,add_assoc]

theorem split_labels (M : Fin 2 ⊕ J → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i,lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      (∀ i : Fin 2,u (.inl i)=lam i.castSucc) ∧
      (powerSum (mergeLeft M) H E t).rank ≤ (selectedSum M beta x z V u).rank := by
  obtain ⟨beta,x,z,V,hx,h0,hp,hV,hr⟩ :=
    actual_for_any_shift (mergeLeft M) H E t lam hl hl0 z0 hz0 hz
  obtain ⟨s,hs,_⟩ := spectral_seed J
  let u := fun a : ℂ => Sum.elim (fun i : Fin 2 => lam i.castSucc)
    (fun j : J => lam 2+a*s j)
  have hu (i : Fin 2 ⊕ J) : Continuous (fun a => u a i) := by
    cases i with
    | inl _ => exact continuous_const
    | inr j => exact continuous_const.add (continuous_id.mul continuous_const)
  have hbase (n : Nodes B L) (i : Fin 2 ⊕ J) : nodes x z n ≠ u 0 i := by
    cases i with
    | inl i => exact hp n i.castSucc
    | inr j => simpa [u] using hp n 2
  have hc : ContinuousAt (fun a => selectedSum M beta x z V (u a)) 0 := by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro p
    unfold selectedSum
    apply tendsto_finsetSum
    intro i _
    apply ContinuousAt.mul continuousAt_const
    have formula (a : ℂ) : kernelEntry beta x z V (u a i) q.2 p.2 =
        ∑ n, projection lengths 0 V ⟨.inr p.2,0⟩ n * (nodes x z n-u a i)⁻¹ *
          columns lengths 0 (nodes x z) (weights beta) n ⟨.inl q.2,(0 : Fin 1)⟩ := by
      rw [kernelEntry,Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    simp only [formula]
    apply tendsto_finsetSum
    intro n _
    exact (continuousAt_const.mul ((continuousAt_const.sub (hu i).continuousAt).inv₀
      (sub_ne_zero.mpr (hbase n i)))).mul continuousAt_const
  have h1 : ∀ᶠ a in 𝓝 (0:ℂ),∀ n i,nodes x z n≠u a i := by
    refine eventually_all.mpr fun n => eventually_all.mpr fun i => ?_
    filter_upwards [(hu i).continuousAt.eventually_ne (hbase n i).symm] with a h using h.symm
  have h2 : ∀ᶠ a in 𝓝 (0:ℂ),∀ i,u a i≠0 := by
    refine eventually_all.mpr fun i => (hu i).continuousAt.eventually_ne ?_
    cases i with
    | inl i => exact hl0 i.castSucc
    | inr j => simpa [u] using hl0 2
  have h3 : ∀ᶠ a in 𝓝 (0:ℂ),∀ i : Fin 2,∀ j : J,u a (.inr j)≠lam i.castSucc := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hu (.inr j)).continuousAt.eventually_ne ?_
    have hn : (2 : Fin 3) ≠ i.castSucc := by fin_cases i <;> decide
    simpa [u] using (hl.ne hn)
  obtain ⟨a,ha,⟨h1',h2',h3'⟩,hr'⟩ :=
    exists_nonzero_rank _ hc (h1.and (h2.and h3))
  refine ⟨beta,x,z,V,u a,hx,h0,hV,?_,h2',h1',fun _ => rfl,?_⟩
  · rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (Fin.castSucc_injective _ (hl hij))
    · exact (h3' i j hij.symm).elim
    · exact (h3' j i hij).elim
    · exact congrArg Sum.inr (hs (mul_left_cancel₀ ha (add_left_cancel hij)))
  · have hu0 : u 0=Sum.elim (fun i : Fin 2 => lam i.castSucc) (fun _ => lam 2) := by
      funext i
      cases i <;> simp [u]
    rw [hu0,merged] at hr'
    exact hr.trans hr'
#print axioms split_labels
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
