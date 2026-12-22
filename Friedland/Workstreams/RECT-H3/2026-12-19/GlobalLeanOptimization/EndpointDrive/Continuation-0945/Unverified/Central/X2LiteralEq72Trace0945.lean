import X2PhysicalNatOutput0945
import X2PhysicalTraceSchedule0945
import X2PhysicalSegmentTail0245
import X2ActualTailCoordinates0245

namespace RectangularH3.X2

/-- For the actual §8.43 state recurrence, each intermediate state has
support in the residue prefix. Every block uses the same nodes and rotation. -/
theorem physical_chain_prefix0945
    {K : Type*} [Field K] {n v w m : ℕ} (hw : w < v)
    (α : Fin n → K) (ha : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (a : K) (hs : ∀ i, a ≠ α i) (ha0 : a ≠ 0)
    (color : Fin v → Bool) (owner : Bool → Fin n) (r : ℕ → ℕ)
    (h y : ℕ → Fin v → K) (X : ℕ → Fin n → Fin v → K)
    (hstart : h 0 = 0)
    (hy : ∀ j < m, ∀ i, i.val+w < v → y j i = 0)
    (hm : ∀ j < m, physicalTraceMoments0945 α a
      (if (j*w)%v+w<v then n else n+1) (h j) (y j) (X j))
    (he : ∀ j < m, physicalNatOutput0945 α (r j) (segmentRotation0245 hw)
      color owner (X j) = h (j+1)) :
    ∀ j ≤ m, onPrefix0945 ((j*w)%v) (h j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hstart]
    intro i _
    rfl
  | succ j ih =>
    intro hj
    have hlt : j < m := by omega
    have hres := segment_residue_step_0245 (j:=j) (u:=(j*w)%v) rfl hw
    rw [hres, ← he j hlt]
    exact physical_nat_step_prefix0945 hw (Nat.mod_lt _ (Nat.zero_lt_of_lt hw))
      α ha hn a hs ha0 color owner (r j) (h j) (y j) (X j)
      (ih (by omega)) (hy j hlt) (hm j hlt)

/-- Backward zero propagation for the entire same physical trace.
No cyclic initial value can remain: the prefix starts at zero, every
intermediate output is linked, and a separate terminal argument supplies h m=0. -/
theorem physical_chain_zero0945
    {K : Type*} [Field K] {n v w m : ℕ} (hw : w < v)
    (α : Fin n → K) (ha : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (a : K) (hs : ∀ i, a ≠ α i) (ha0 : a ≠ 0)
    (color : Fin v → Bool) (owner : Bool → Fin n) (r : ℕ → ℕ)
    (h y : ℕ → Fin v → K) (X : ℕ → Fin n → Fin v → K)
    (hstart : h 0 = 0) (hend : h m = 0)
    (hy : ∀ j < m, ∀ i, i.val+w < v → y j i = 0)
    (hm : ∀ j < m, physicalTraceMoments0945 α a
      (if (j*w)%v+w<v then n else n+1) (h j) (y j) (X j))
    (he : ∀ j < m, physicalNatOutput0945 α (r j) (segmentRotation0245 hw)
      color owner (X j) = h (j+1)) :
    (∀ j ≤ m, h j = 0) ∧ (∀ j < m, y j = 0 ∧ X j = 0) := by
  have hp := physical_chain_prefix0945 hw α ha hn a hs ha0 color owner r h y X hstart hy hm he
  have hstep (j : ℕ) (hj : j < m) (hz : h (j+1) = 0) :
      h j = 0 ∧ y j = 0 ∧ X j = 0 :=
    physical_nat_step_zero0945 hw α ha hn a hs ha0 color owner (r j) _ _ _
      (hy j hj) (hm j hj) (fun _ => hp j (by omega)) ((he j hj).trans hz)
  have hrev (s : ℕ) : ∀ j, j+s=m → h j=0 := by
    induction s with
    | zero =>
      intro j hj
      have eq : j=m := by omega
      rwa [eq]
    | succ s ih =>
      intro j hj
      exact (hstep j (by omega) (ih (j+1) (by omega))).1
  have hz (j : ℕ) (hj : j≤m) : h j=0 :=
    hrev (m-j) j (by omega)
  exact ⟨hz,fun j hj => (hstep j hj (hz _ (by omega))).2⟩

end RectangularH3.X2

namespace RectangularH3.X2

/-- After the prefix count in (8.43), the zero-defect deficit budget forces
the positive terminal length to be at least k when w>0. At length k its
actual incoming prefix is disjoint from the physical free tail. -/
theorem physical_terminal_budget0945 {k v w u r : ℕ}
    (hw : 0 < w) (hb : u + (k*v+w) ≤ (r+1)*v) :
    k ≤ r ∧ (r=k → u+w ≤ v) := by
  constructor
  · by_cases hk : k ≤ r
    · exact hk
    · have hrv := Nat.mul_le_mul_right v (show r+1 ≤ k by omega)
      omega
  · rintro rfl
    rw [Nat.add_mul, Nat.one_mul] at hb
    omega

/-- Zero-defect positive terminal, in the actual shared physical history.
All stages, powers, rotated labels and node arrays are explicit. This is
the literal moment-side nullity step, not a readback assumption to a
different projected receiver matrix. -/
theorem physical_positive_trace_zero0945
    {K : Type*} [Field K] {k v w m rEnd : ℕ} (hw : w < v) (hw0 : 0 < w)
    (α : Fin (k+1) → K) (ha : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (a : K) (hs : ∀ i, a ≠ α i) (ha0 : a ≠ 0)
    (color : Fin v → Bool) (owner : Bool → Fin (k+1))
    (h y : ℕ → Fin v → K) (X : ℕ → Fin (k+1) → Fin v → K)
    (hstart : h 0 = 0)
    (hy : ∀ j ≤ m, ∀ i, i.val+w < v → y j i = 0)
    (hm : ∀ j < m, physicalTraceMoments0945 α a
      (if (j*w)%v+w<v then k+1 else k+2) (h j) (y j) (X j))
    (he : ∀ j < m, physicalNatOutput0945 α
      (if (j*w)%v+w<v then k else k+1)
      (segmentRotation0245 hw) color owner (X j) = h (j+1))
    (hmEnd : physicalTraceMoments0945 α a (rEnd+1) (h m) (y m) (X m))
    (heEnd : physicalNatOutput0945 α rEnd (segmentRotation0245 hw)
      color owner (X m) = 0)
    (hb : (m*w)%v + (k*v+w) ≤ (rEnd+1)*v) :
    (∀ j ≤ m, h j = 0) ∧ (∀ j ≤ m, y j = 0 ∧ X j = 0) := by
  let r j := if (j*w)%v+w<v then k else k+1
  have hyt (j : ℕ) (hj : j<m) := hy j (by omega)
  have hp := physical_chain_prefix0945 hw α ha hn a hs ha0 color owner r h y X hstart hyt hm he
  have hbudget := physical_terminal_budget0945 hw0 hb
  have hlast : h m=0 ∧ y m=0 ∧ X m=0 := by
    by_cases hEq : rEnd=k
    · have hShort : physicalTraceMoments0945 α a (k+1) (h m) (y m) (X m) := by
        simpa only [hEq] using hmEnd
      let z : Fin (k+1) := ⟨0, by omega⟩
      refine physical_terminal_short_zero0945 hw (hbudget.2 hEq) α ha hn a hs
        color owner z _ _ _ (hp m le_rfl) (hy m le_rfl) hShort ?_
      exact funext fun j => (physical_nat_output_eq_zero_iff0945 α hn rEnd _ color owner _ z rfl j).mp
        (congrFun heEnd j)
    · have htrunc : k+2 ≤ rEnd+1 := by have := hbudget.1; omega
      have hLong : physicalTraceMoments0945 α a (k+2) (h m) (y m) (X m) := by
        intro t j
        exact hmEnd (Fin.castLE htrunc t) j
      exact physical_terminal_long_nat_zero0945 hw α ha hn a hs ha0 color owner rEnd
        _ _ _ hLong heEnd
  have hu := physical_chain_zero0945 hw α ha hn a hs ha0 color owner r h y X
    hstart hlast.1 hyt hm he
  exact ⟨hu.1,fun j hj => by
    by_cases h2 : j=m
    · subst j; exact hlast.2
    · exact hu.2 j (by omega)⟩

end RectangularH3.X2

namespace RectangularH3.X2
open scoped BigOperators

abbrev NearState0945 (K : Type*) (k v w : ℕ) :=
  (Fin (k+1) → Fin v → K) × (Fin w → K)

/-- Literal diagonal D₀^r on the paper's owner blocks and last block. -/
def nearDiagonalPower0945 {K : Type*} [Field K] {k v w : ℕ}
    (α : Fin (k+1) → K) (a : K) (r : ℕ) (Z : NearState0945 K k v w) :
    NearState0945 K k v w :=
  (fun i j => α i ^ r * Z.1 i j, a^r • Z.2)

/-- Literal N on V^(k+1) and the physically embedded last w coordinates. -/
noncomputable def nearSectionN0945 {K : Type*} [Field K] {k v w : ℕ}
    (hw : w ≤ v) (Z : NearState0945 K k v w) : Fin v → K :=
  fun j => (∑ i, Z.1 i j) + segmentTailEmbed0245 hw Z.2 j

theorem nearSectionN_power_read0945 {K : Type*} [Field K] {k v w : ℕ}
    (hw : w ≤ v) (α : Fin (k+1) → K) (a : K) (r : ℕ) (Z : NearState0945 K k v w)
    (j : Fin v) :
    nearSectionN0945 hw (nearDiagonalPower0945 α a r Z) j =
      (∑ i, α i ^ r * Z.1 i j) + a ^ r * segmentTailEmbed0245 hw Z.2 j := by
  change _ + (segmentTailEmbed0245 hw (a^r • Z.2)) j = _
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

theorem nearSectionN_power_zero0945 {K : Type*} [Field K] {k v w : ℕ}
    (hw : w ≤ v) (α : Fin (k+1) → K) (a : K) (Z : NearState0945 K k v w) :
    nearSectionN0945 hw (nearDiagonalPower0945 α a 0 Z) = nearSectionN0945 hw Z := by
  simp [nearDiagonalPower0945]

def nearEq72Length0945 (k v w m rEnd j : ℕ) : ℕ :=
  if j<m then ((j+1)*(k*v+w))/v - (j*(k*v+w))/v else rEnd

/-- The literal §8.40–43 equations on the actual section (72), in the
positive-terminal w>0, zero-defect branch. No additional terminal-kernel
axiom: the positive moments, the chronological transfers and the
vanishing of the final output suffice. The conversion preserves each
original tail coordinate, not only its dimension. -/
theorem near_eq72_positive_zero0945
    {K : Type*} [Field K] {k v w m rEnd : ℕ} (hw : w < v) (hw0 : 0 < w)
    (α : Fin (k+1) → K) (ha : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (a : K) (hs : ∀ i, a ≠ α i) (ha0 : a ≠ 0)
    (color : Fin v → Bool) (owner : Bool → Fin (k+1))
    (Z : ℕ → NearState0945 K k v w)
    (hstart : nearSectionN0945 hw.le (Z 0) = 0)
    (hpositive : ∀ j ≤ m, ∀ t : Fin (nearEq72Length0945 k v w m rEnd j + 1),
      0 < t.val → nearSectionN0945 hw.le (nearDiagonalPower0945 α a t.val (Z j)) = 0)
    (hcarry : ∀ j < m,
      physicalNatOutput0945 α (nearEq72Length0945 k v w m rEnd j)
        (segmentRotation0245 hw) color owner (Z j).1 = nearSectionN0945 hw.le (Z (j+1)))
    (houtput : physicalNatOutput0945 α rEnd (segmentRotation0245 hw) color owner (Z m).1 = 0)
    (hbudget : ((m*(k*v+w))/v + rEnd+1 + (m+1))*(k*v+w) ≤
      ((k*v+w)+v)*((m*(k*v+w))/v+rEnd+1)) :
    ∀ j ≤ m, Z j = 0 := by
  let h j := nearSectionN0945 hw.le (Z j)
  let y j := segmentTailEmbed0245 hw.le (Z j).2
  let X j := (Z j).1
  have ht (j : ℕ) (_hj : j≤m) (i : Fin v) (hi : i.val+w<v) : y j i=0 := by
    change (if hx : v-w≤i.val then (Z j).2 ⟨i.val-(v-w),by omega⟩ else 0)=0
    rw [dif_neg (by omega)]
  have hm (j : ℕ) (hj : j≤m) : physicalTraceMoments0945 α a
      (nearEq72Length0945 k v w m rEnd j+1) (h j) (y j) (X j) := by
    intro t i
    change (∑ s, α s ^ t.val * (Z j).1 s i) + a ^ t.val * segmentTailEmbed0245 hw.le (Z j).2 i
      = (0:K)^t.val * nearSectionN0945 hw.le (Z j) i
    rw [← nearSectionN_power_read0945]
    by_cases h0 : t.val=0
    · rw [h0,nearSectionN_power_zero0945,pow_zero,one_mul]
    · rw [hpositive j hj t (Nat.pos_of_ne_zero h0), Pi.zero_apply,zero_pow h0,zero_mul]
  have hl (j : ℕ) (hj : j<m) : nearEq72Length0945 k v w m rEnd j =
      if (j*w)%v+w<v then k else k+1 := by
    simp [nearEq72Length0945,hj,physical_length_increment0945 (k:=k) hw]
  have hm' (j : ℕ) (hj : j<m) : physicalTraceMoments0945 α a
      (if (j*w)%v+w<v then k+1 else k+2) (h j) (y j) (X j) := by
    have hE : (if (j*w)%v+w<v then k+1 else k+2) = nearEq72Length0945 k v w m rEnd j+1 := by
      rw [hl j hj]
      by_cases hh : (j*w)%v+w<v <;> simp [hh]
    rw [hE]
    exact hm j hj.le
  have hc (j : ℕ) (hj : j<m) : physicalNatOutput0945 α
      (if (j*w)%v+w<v then k else k+1) (segmentRotation0245 hw)
      color owner (X j) = h (j+1) := by
    rw [← hl j hj]
    exact hcarry j hj
  have hmEnd : physicalTraceMoments0945 α a (rEnd+1) (h m) (y m) (X m) := by
    simpa [nearEq72Length0945] using hm m le_rfl
  obtain ⟨_,hzero⟩ := physical_positive_trace_zero0945 hw hw0 α ha hn a hs ha0
    color owner h y X hstart ht hm' hc hmEnd houtput
    (physical_terminal_budget_of_zero_defect0945 m k v w rEnd hbudget)
  intro j hj
  obtain ⟨hy,hx⟩ := hzero j hj
  apply Prod.ext
  · exact hx
  · apply segment_tail_embed_injective_0245 hw.le
    change segmentTailEmbed0245 hw.le (Z j).2 = segmentTailEmbed0245 hw.le 0
    rw [map_zero]
    exact hy

end RectangularH3.X2