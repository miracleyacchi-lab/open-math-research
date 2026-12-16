import PacketBinBlocks

/-!
# Packing all coefficient blocks without a spacer

Select any maximal derivative block and place it first after the ordinary
block. All others retain their original order. Marker endpoints and their
separation follow from monotonicity of partial sums over finite sets.
-/
namespace RectangularH3.Packet.Bin
open Finset

variable {m n : ℕ}

theorem pack (o : Fin n) (w : Fin n → ℕ) (hw : ∀ j, 0 < w j)
    (hs : ∑ j, w j ≤ m) : ∃ L : Layout m n, L.ord=o ∧ L.w=w := by
  let v (j : Fin n) := if j=o then 0 else w j
  obtain ⟨d,_,hd⟩ := exists_max_image univ v ⟨o,mem_univ o⟩
  let stage (j : Fin n) := if j=o then 0 else if j=d then 1 else j.val+2
  have hi : Function.Injective stage := by
    intro i j h
    simp only [stage] at h
    split_ifs at h <;> omega
  let cut (j : Fin n) := univ.filter (fun i => stage i ≤ stage j)
  let s (j : Fin n) := ∑ i ∈ cut j, w i
  have own (j : Fin n) : w j ≤ s j :=
    Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (by simp [cut])
  have sm (j : Fin n) : s j ≤ m :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hs
  have sep (i j : Fin n) (h : stage i < stage j) : s i + w j ≤ s j := by
    have hj : j ∉ cut i := by simp [cut,h.not_ge]
    have hset : insert j (cut i) ⊆ cut j := by
      intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · simp [cut]
      exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hl).2 h.le⟩
    rw [Nat.add_comm]
    exact (sum_insert hj).symm.le.trans (sum_le_sum_of_subset hset)
  let A (j : Fin n) : Fin m := ⟨s j - 1,by have := sm j; have := own j; have := hw j; omega⟩
  have ha (j : Fin n) : (A j).val + 1 = s j := Nat.sub_add_cancel ((hw j).trans_le (own j))
  have hab (i j : Fin n) (h : stage i < stage j) : A i < A j := by
    have := sep i j h
    have := ha i; have := ha j; have := hw j
    omega
  have hle (j : Fin n) (hj : j ≠ o) : w j ≤ v d := by
    simpa only [v,if_neg hj] using hd j (mem_univ _)
  have hfirst (j : Fin n) (hj : j ≠ o) : w o + v d ≤ (A j).val + 1 := by
    have hdo : d ≠ o := by
      intro he
      have := hle j hj
      simp only [v,if_pos he] at this
      exact (hw j).not_ge this
    have h₁ : stage o < stage d := by simp [stage,hdo]
    have h₂ : stage d ≤ stage j := by
      unfold stage
      split_ifs <;> omega
    have h₃ : s d ≤ s j := (sum_le_sum_of_subset (fun i hi' =>
      mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi').2 h₂⟩))
    rw [ha,show v d = w d from if_neg hdo]
    exact (Nat.add_le_add_right (own o) _).trans ((sep o d h₁).trans h₃)
  have hap (i j : Fin n) (h : A i < A j) : (A i).val + w j ≤ (A j).val := by
    have hs' : stage i < stage j := by
      rcases lt_trichotomy (stage i) (stage j) with hl|he|hg
      · exact hl
      · exact False.elim (h.ne (congrArg A (hi he)))
      exact False.elim ((hab j i hg).not_ge h.le)
    have := sep i j hs'
    have := ha i; have := ha j
    omega
  have hinj : Function.Injective A := by
    intro i j h
    rcases lt_trichotomy (stage i) (stage j) with hl|he|hg
    · exact False.elim ((hab i j hl).ne h)
    · exact hi he
    exact False.elim ((hab j i hg).ne h.symm)
  exact ⟨⟨o,w,v d,A,hw,fun j => (own j).trans (ha j).ge,hle,hfirst,hap,hinj⟩,rfl,rfl⟩

#print axioms pack
end RectangularH3.Packet.Bin
