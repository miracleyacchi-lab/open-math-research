import ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily

/-! Exact ordered probe allocation. Each early sector consumes a
whole number of three-dimensional radial pairs. Only the last
joint sector may waste one or two radial directions. The assigned
labels are disjoint subintervals of the ORIGINAL Fin E. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation

open SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Nat Classical

def «prefix» (cap : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,cap j

theorem prefix_zero (cap : ℕ → ℕ) : «prefix» cap 0=0 := by
  simp [«prefix»]

theorem prefix_succ (cap : ℕ → ℕ) (i : ℕ) :
    «prefix» cap (i+1)=«prefix» cap i+cap i := by
  simp only [«prefix»,Finset.sum_range_succ]

theorem prefix_mono (cap : ℕ → ℕ) : Monotone («prefix» cap) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefix_succ]
  omega

def start (cap : ℕ → ℕ) (E i : ℕ) : ℕ := min E («prefix» cap i)

def count (cap : ℕ → ℕ) (E i : ℕ) : ℕ :=
  min (E-«prefix» cap i) (cap i)

theorem start_mono (cap : ℕ → ℕ) (E : ℕ) : Monotone (start cap E) := by
  intro i j hij
  exact min_le_min le_rfl (prefix_mono cap hij)

theorem start_succ (cap : ℕ → ℕ) (E i : ℕ) :
    start cap E i+count cap E i=start cap E (i+1) := by
  unfold start count
  rw [prefix_succ]
  omega

theorem count_le (cap : ℕ → ℕ) (E i : ℕ) : count cap E i ≤ cap i :=
  Nat.min_le_right _ _

theorem sum_count (cap : ℕ → ℕ) (E n : ℕ) :
    (∑ i ∈ Finset.range n,count cap E i)=start cap E n := by
  induction n with
  | zero => simp [start,«prefix»]
  | succ n ih => rw [Finset.sum_range_succ,ih,start_succ]

theorem sum_count_le (cap : ℕ → ℕ) (E n : ℕ) :
    (∑ i ∈ Finset.range n,count cap E i) ≤ E := by
  rw [sum_count]
  exact Nat.min_le_left _ _

/-- The actual external labels, selected in their prescribed order. -/
def embed (cap : ℕ → ℕ) (E i : ℕ) : Fin (count cap E i) ↪ Fin E where
  toFun p := ⟨start cap E i+p.val,by
    have H := start_succ cap E i
    have H' : start cap E (i+1) ≤ E := Nat.min_le_left _ _
    have hp := p.isLt
    omega⟩
  inj' := by
    intro p q H
    apply Fin.ext
    have h := congrArg Fin.val H
    change start cap E i+p.val=start cap E i+q.val at h
    omega

theorem embed_lt (cap : ℕ → ℕ) (E i j : ℕ) (hij : i < j)
    (p : Fin (count cap E i)) (q : Fin (count cap E j)) :
    (embed cap E i p).val <(embed cap E j q).val := by
  have H := start_succ cap E i
  have H' := start_mono cap E (show i+1 ≤ j by omega)
  have hp := p.isLt
  change start cap E i+p.val < start cap E j+q.val
  omega

/-- All selected labels are distinct across sector boundaries too. -/
def combined (cap : ℕ → ℕ) (E n : ℕ) :
    (Σ i : Fin n,Fin (count cap E i.val)) ↪ Fin E where
  toFun q := embed cap E q.1.val q.2
  inj' := by
    rintro ⟨i,p⟩ ⟨j,q⟩ H
    have hij : i=j := by
      by_contra h
      rcases lt_or_gt_of_ne h with h₁|h₂
      · have hc := embed_lt cap E i.val j.val h₁ p q
        exact (ne_of_lt hc) (congrArg Fin.val H)
      · have hc := embed_lt cap E j.val i.val h₂ q p
        exact (ne_of_lt hc) (congrArg Fin.val H).symm
    subst j
    have hp : p=q := (embed cap E i.val).injective H
    subst q
    rfl

/-- Assign one source block per sector to each selected original
label. Any unused excess label is assigned the anchor and can be
specialized to zero. -/
noncomputable def source (L : Layout) (cap : ℕ → ℕ) (E n : ℕ)
    (a : Fin n → Block L) (p : Fin E) : Block L :=
  if h : ∃ q : Σ i : Fin n,Fin (count cap E i.val),
    combined cap E n q=p then a (Classical.choose h).1
  else anchorBlock L

theorem source_embed (L : Layout) (cap : ℕ → ℕ) (E n : ℕ)
    (a : Fin n → Block L) (i : Fin n) (p : Fin (count cap E i.val)) :
    source L cap E n a (embed cap E i.val p)=a i := by
  classical
  have h : ∃ q : Σ i : Fin n,Fin (count cap E i.val),
      combined cap E n q=embed cap E i.val p := ⟨⟨i,p⟩,rfl⟩
  unfold source
  rw [dif_pos h]
  have H : Classical.choose h=(⟨i,p⟩ : Σ i : Fin n,Fin (count cap E i.val)) :=
    (combined cap E n).injective (Classical.choose_spec h)
  rw [H]

/-- The «prefix» rank gain in all earlier sectors plus the final
joint sector equals the optimal original three-arm «prefix» gain.
Earlier capacities are whole radial-pair counts, not row counts. -/
theorem exact_gain (cap : ℕ → ℕ) (E n J : ℕ) :
    3*(∑ i ∈ Finset.range n,count cap E i)+
      min (3*(E-«prefix» cap n)) J=
      min (3*E) (3*«prefix» cap n+J) := by
  rw [sum_count]
  exact (SatelliteSectorBudget.prefix_capacity E («prefix» cap n) J).symm

/-- The last joint sector has capacity ceil(J/3).
No unused suffix contributes rank beyond the actual row count. -/
theorem final_gain (cap : ℕ → ℕ) (E n J : ℕ) (hcap : cap n=(J+2)/3) :
    min (3*count cap E n) J=min (3*(E-«prefix» cap n)) J := by
  unfold count
  rw [hcap]
  omega

theorem allocated_gain (cap : ℕ → ℕ) (E n J : ℕ) (hcap : cap n=(J+2)/3) :
    3*(∑ i ∈ Finset.range n,count cap E i)+min (3*count cap E n) J=
      min (3*E) (3*«prefix» cap n+J) := by
  rw [final_gain cap E n J hcap,exact_gain]

#print axioms sum_count
#print axioms combined
#print axioms source_embed
#print axioms allocated_gain

end ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation
