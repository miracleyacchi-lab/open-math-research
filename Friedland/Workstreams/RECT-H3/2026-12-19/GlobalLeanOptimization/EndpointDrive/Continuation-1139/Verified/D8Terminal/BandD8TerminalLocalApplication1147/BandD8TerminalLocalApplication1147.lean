import BandD8TerminalApplication1116
import BandD8TerminalFactors1141
import BandD8TerminalRaw1142
import BandD8LocalPhysicalWindows1139

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix
open scoped Matrix BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev cap := case3aD8Cap1104
private abbrev d8 := case3aD8Input1104
private abbrev Vars (dim : ℕ → ℕ) (j : ℕ) := windowVars (c:=375) (f:=8) cap dim j
private abbrev Fresh := Fin 375 → Matrix U E F
private abbrev Banks (dim : ℕ → ℕ) := (j : ℕ) → Matrix (Vars dim j) (Fin (dim (j+1))) F
private def oldSlice : Fin 375 := ⟨373,by decide⟩
private def newSlice : Fin 375 := ⟨374,by decide⟩
private def picked60 : E → introduced (c:=375) cap 60 × E :=
  fun k => (⟨oldSlice, by decide +kernel⟩,k)
private def picked61 : E → introduced (c:=375) cap 61 × E :=
  fun k => (⟨newSlice, by decide +kernel⟩,k)
private def pull3 {n : ℕ} (h : n=3) (i : O) : Fin n :=
  ⟨i.val,by have := i.isLt; omega⟩

private theorem pull3_mulVec {n : ℕ} (h : n=3) (M : Matrix E (Fin n) F) (u : Fin n → F) :
    M.mulVec u = (M.submatrix id (pull3 h)).mulVec (u ∘ pull3 h) := by
  subst n
  rfl

private def oldVector (dim : ℕ → ℕ) (h61 : dim 61=3) (x : Vars dim 61 → F) : O → F :=
  x ∘ Sum.inl ∘ pull3 h61
private def newVector {dim : ℕ → ℕ} (x : Vars dim 61 → F) : E → F :=
  x ∘ Sum.inr ∘ picked61

/-- The protected tail block uses the same carry bank at stage 60;
no reindexing by an arbitrary cardinal equivalence. -/
def terminalTail (dim : ℕ → ℕ) (B : Banks dim) (h61 : dim 61=3) : Matrix E O F :=
  (B 60).submatrix (Sum.inr ∘ picked60) (pull3 h61)

private theorem old_vec_read (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (h61 : dim 61=3)
    (hf : fresh oldSlice = fresh373) (hb : terminalTail dim B h61 = tail60)
    (x : Vars dim 61 → F) :
    bandPreRead1104 cap dim 61 fresh (bandAllRead1104 cap dim fresh B 61) x oldSlice =
      (fresh373 * tail60).mulVec (oldVector dim h61 x) := by
  rw [bandPreRead1104, dif_pos (by decide : oldSlice.val < cap 61)]
  rw [case3aD8_read_previous_fresh1139 dim fresh B 60 oldSlice
    (by decide : cap 60 ≤ oldSlice.val) (by decide : oldSlice.val<cap (60+1))]
  rw [case3aD8_previousFreshMap1139, hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [pull3_mulVec h61]
  change (fresh373).mulVec ((terminalTail dim B h61).mulVec (oldVector dim h61 x)) = _
  rw [hb]

private theorem new_vec_read (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim)
    (hf : fresh newSlice = fresh374) (x : Vars dim 61 → F) :
    bandPreRead1104 cap dim 61 fresh (bandAllRead1104 cap dim fresh B 61) x newSlice =
      fresh374.mulVec (newVector x) := by
  rw [bandPreRead1104, dif_neg (by decide : ¬ newSlice.val < cap 61),
    dif_pos (by decide : newSlice.val < cap (61+1)), hf]
  rfl

private theorem V_mulVec_pack (dim : ℕ → ℕ) (h61 : dim 61=3) (x : Vars dim 61 → F) (k : U) :
    V.mulVec (terminalPack dim h61 x) k =
      wOld * ((fresh373*tail60).mulVec (oldVector dim h61 x)) k +
      wNew * (fresh374.mulVec (newVector x)) k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add (a:=3) (b:=8), Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi : (Fin.castAdd 8 i).val <3 := i.isLt
    rw [V_read, dif_pos hi, terminalPack, dif_pos hi]
    change (wOld * (fresh373*tail60) k i) * oldVector dim h61 x i =
      wOld * ((fresh373*tail60) k i * oldVector dim h61 x i)
    ring
  · apply Finset.sum_congr rfl
    intro i _
    have hi : ¬ (Fin.natAdd 3 i).val < 3 := by change ¬ (3+i.val)<3; omega
    have he : (⟨(Fin.natAdd 3 i).val-3,by have := i.isLt; omega⟩ : E) = i :=
      Fin.ext (by change (3+i.val)-3=i.val; omega)
    rw [V_read, dif_neg hi, terminalPack, dif_neg hi, he]
    change (wNew * fresh374 k i) * newVector x i = wNew * (fresh374 k i * newVector x i)
    ring

private theorem terminal_weight_support (s : Fin 375)
    (hs : s ≠ oldSlice ∧ s ≠ newSlice) :
    case3aD8WindowWeight1104 ⟨61,by decide⟩ s = 0 := by
  unfold case3aD8WindowWeight1104
  apply if_neg
  intro h
  have hh : 373 ≤ s.val ∧ s.val < 375 := h
  rcases (show s.val=373 ∨ s.val=374 by omega) with hb|hb
  · exact hs.1 (Fin.ext hb)
  · exact hs.2 (Fin.ext hb)

private theorem weighted_terminal_read (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim)
    (h61 : dim 61=3) (hOld : fresh oldSlice = fresh373) (hNew : fresh newSlice = fresh374)
    (hB : terminalTail dim B h61 = tail60) (x : Vars dim 61 → F) (k : U) :
    (∑ s : Fin 375, case3aD8WindowWeight1104 ⟨61,by decide⟩ s *
      bandPreRead1104 cap dim 61 fresh (bandAllRead1104 cap dim fresh B 61) x s k) =
    V.mulVec (terminalPack dim h61 x) k := by
  classical
  let W (s : Fin 375) : F := case3aD8WindowWeight1104 ⟨61,by decide⟩ s *
    bandPreRead1104 cap dim 61 fresh (bandAllRead1104 cap dim fresh B 61) x s k
  let ss : Finset (Fin 375) := {oldSlice,newSlice}
  have hs : ∑ s ∈ ss, W s = ∑ s, W s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hn
    have hn' : s ≠ oldSlice ∧ s ≠ newSlice := by simpa [ss,not_or] using hn
    dsimp only [W]
    rw [terminal_weight_support s hn', zero_mul]
  rw [V_mulVec_pack]
  change (∑ s, W s) = _
  rw [← hs]
  have hne : oldSlice ≠ newSlice := by decide
  have hmem : oldSlice ∉ ({newSlice} : Finset (Fin 375)) :=
    fun h => hne (Finset.mem_singleton.mp h)
  change (∑ s ∈ insert oldSlice {newSlice}, W s) = _
  rw [Finset.sum_insert hmem, Finset.sum_singleton]
  dsimp only [W]
  have hw0 : case3aD8WindowWeight1104 ⟨61,by decide⟩ oldSlice = wOld :=
    terminal_weights_actual.1
  have hw1 : case3aD8WindowWeight1104 ⟨61,by decide⟩ newSlice = wNew :=
    terminal_weights_actual.2
  rw [hw0, hw1,
    old_vec_read dim fresh B h61 hOld hB, new_vec_read dim fresh B hNew]

/-- Physical terminal hKernel from the selected read of the same pair
basis N, the two exact fresh slices, and the eight explicit B60 rows. -/
theorem terminal_step_of_exact_factors1147
    (N : Matrix (Fin 13 × Fin 38) U F) (fresh : Fresh) (dim : ℕ → ℕ) (B : Banks dim)
    (h61 : dim 61=3)
    (hArm : ∀ i k, case3aD8C1104 N (⟨436,by decide⟩ : Fin d8.r) (readRow i) k =
      selectedArm i k)
    (hOld : fresh oldSlice = fresh373) (hNew : fresh newSlice = fresh374)
    (hB : terminalTail dim B h61 = tail60)
    (x : Vars dim 61 → F)
    (hx : case3aD8Test1104 N 61
      (bandPreRead1104 cap dim 61 fresh (bandAllRead1104 cap dim fresh B 61) x) = 0) :
    ∃ z, (B 61).mulVec z = x := by
  refine terminal_step_of_readback N fresh dim B h61 ?_ x hx
  intro u i
  rw [case3aD8Test1104, dif_pos (by decide : 61<62)]
  change (case3aD8C1104 N (⟨436,by decide⟩ : Fin d8.r)).mulVec _ (readRow i) = _
  have hVec := funext (weighted_terminal_read dim fresh B h61 hOld hNew hB u)
  rw [hVec]
  calc
    _ = (selectedArm.mulVec (V.mulVec (terminalPack dim h61 u))) i := by
      simp only [Matrix.mulVec, dotProduct, hArm]
    _ = _ := by rw [Matrix.mulVec_mulVec, factor_minor]

#print axioms terminal_step_of_exact_factors1147
end RectangularH3.LowDeficit.BAND.D8Terminal
