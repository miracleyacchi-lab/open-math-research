import CenteredRoute125
import CenteredPrice126
import Mathlib.Data.Fintype.EquivFin

/-! A concrete split packet. The anchors are exactly the d positions
called derivatives in CENTERED (2), before filtering by destination.
The same complementary set of M-d labels corrects every derivative. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {a b c r m s kc q d : ℕ}

structure OrderedPacket (S : Scheme a r) (b m s kc q d : ℕ) where
  D : Fin m ↪ Fin r
  U : Fin s ↪ Fin r
  owner : Fin a
  heir : Fin a
  owner_eq : ∀ j, S.owner (D j) = owner
  heir_eq : ∀ j, S.successor (D j) = heir
  succ_eq : ∀ j, S.owner (U j) = heir
  ordered : ∀ i j, i < j → D i < D j
  tail_eq : ∀ j, S.tail (D j) = decide (kc ≤ j.val)
  width : m = kc + q
  defect : m = (b-s) + d
  core : d < kc
  tails : q ≤ d

namespace OrderedPacket
variable {S : Scheme a r} (P : OrderedPacket S b m s kc q d)

def selectedVal (v : Fin m) (j : Fin d) : ℕ :=
  if v.val < kc then (if j.val < v.val then j.val else j.val+1)
  else (if j.val < v.val - kc then kc+j.val else j.val-(v.val-kc))

include P in
theorem selected_lt (v : Fin m) (j : Fin d) : selectedVal (kc:=kc) v j < m := by
  have := P.width; have := P.core
  have := v.isLt; have := j.isLt
  unfold selectedVal
  split <;> split <;> omega

def selected (v : Fin m) : Fin d ↪ Fin m :=
  ⟨fun j => ⟨selectedVal (kc:=kc) v j,P.selected_lt v j⟩, by
    intro j l h; apply Fin.ext
    have hh : selectedVal (kc:=kc) v j = selectedVal (kc:=kc) v l := congrArg Fin.val h
    have := P.width; have := P.core
    have := v.isLt; have := j.isLt; have := l.isLt
    unfold selectedVal at hh
    split at hh <;> split at hh <;> split at hh <;> omega⟩

include P in
theorem selected_ne (v : Fin m) (j : Fin d) : P.selected v j ≠ v := by
  intro h
  have eq : selectedVal (kc:=kc) v j = v.val := congrArg Fin.val h
  have := P.core; have := j.isLt
  unfold selectedVal at eq
  split at eq <;> split at eq <;> omega

theorem selected_core (v : Fin m) (h : v.val < kc) (j : Fin d) :
    (P.selected v j).val < kc := by
  have := P.core; have := j.isLt
  change selectedVal _ _ < _
  unfold selectedVal
  simp only [if_pos h]
  split <;> omega

theorem selected_prior (v : Fin m) (h : kc ≤ v.val) (j : Fin d)
    (hj : kc ≤ (P.selected v j).val) : P.selected v j < v := by
  have := P.core; have := j.isLt
  change kc ≤ selectedVal _ _ at hj
  change selectedVal _ _ < _
  unfold selectedVal at *
  simp only [if_neg (Nat.not_lt.mpr h)] at hj ⊢
  by_cases hn : j.val < v.val-kc
  · simp only [if_pos hn] at hj ⊢; omega
  simp only [if_neg hn] at hj ⊢
  omega

theorem earlier_core_mem (v l : Fin m) (vcore : v.val < kc) (ne : l ≠ v)
    (j : Fin d) (h : l ≤ P.selected v j) : l ∈ Set.range (P.selected v) := by
  have hlne : l.val ≠ v.val := fun eq => ne (Fin.ext eq)
  have hj := j.isLt
  have hs : l.val ≤ selectedVal (kc:=kc) v j := h
  unfold selectedVal at hs
  simp only [if_pos vcore] at hs
  by_cases hy : l < v
  · have lt : l.val < d := by
      change l.val < v.val at hy
      split at hs <;> omega
    refine ⟨⟨l.val,lt⟩,Fin.ext ?_⟩
    change selectedVal v _ = _
    unfold selectedVal
    rw [if_pos vcore, if_pos (show l.val < v.val from hy)]
  · have hy' : v.val < l.val := by
      change ¬ l.val < v.val at hy
      omega
    have lt : l.val-1 < d := by split at hs <;> omega
    refine ⟨⟨l.val-1,lt⟩,Fin.ext ?_⟩
    change selectedVal v _ = _
    unfold selectedVal
    simp only [if_pos vcore,if_neg (by omega : ¬ l.val-1 < v.val)]
    omega

theorem prior_tail_mem (v l : Fin m) (v_tail : kc ≤ v.val)
    (l_tail : kc ≤ l.val) (h : l < v) : l ∈ Set.range (P.selected v) := by
  have hm := P.width; have hq := P.tails; have hv := v.isLt
  have hv' : l.val < v.val := h
  have lt : l.val-kc < d := by omega
  refine ⟨⟨l.val-kc,lt⟩,Fin.ext ?_⟩
  change selectedVal v _ = _
  unfold selectedVal
  simp only [if_neg (Nat.not_lt.mpr v_tail),if_pos (by omega : l.val-kc < v.val-kc)]
  omega

/-- No numeric search is required to choose these particular pivot corrections.
The complement is a subtype, rather than an explicit exponential list of bases. -/
abbrev Complement (v : Fin m) := {j : Fin m // j ∉ Set.range (P.selected v)}

def correction (v : Fin m) : Fin (b-s) ↪ Fin m := by
  classical
  let C := P.Complement v
  have he : Fintype.card C = b-s := by
    let A : Finset (Fin m) := Finset.univ.map (P.selected v)
    have hA : A.card = d := by simp [A]
    have hf : Fintype.card C = Aᶜ.card := by
      rw [←Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun x => by simp [A,Set.mem_range])
    rw [hf,Finset.card_compl,hA,Fintype.card_fin,P.defect,Nat.add_sub_cancel]
  exact ((Fintype.equivFinOfCardEq he).symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem correction_away (v : Fin m) (u : Fin (b-s)) :
    P.correction v u ∉ Set.range (P.selected v) := by
  simp only [correction,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Function.Embedding.subtype_apply]
  exact ((Fintype.equivFinOfCardEq _ : P.Complement v ≃ Fin (b-s)).symm u).property

#print axioms selected
#print axioms correction_away
end OrderedPacket
end
end RectangularH3.Centered
