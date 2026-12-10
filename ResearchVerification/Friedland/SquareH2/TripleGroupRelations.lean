import ResearchVerification.Friedland.SquareH2.RowSpanIncrement
import ResearchVerification.Friedland.SquareH2.OrderedBlockPivot

/-! Select one actual failed-row relation at each bad stage in a
three-plane outgoing group. All previous rows are A y_s, plus
the two additional own rows when the receiver label is earlier.
At the current own label there are three new rows; at any other
label just the one A row.

If the own increment is deficient, use that relation, retaining
only its actual new-basis coefficients. Otherwise use one
failed other block. The number of missing rows over ALL blocks
at this step plus the number of relation coefficients is at
most 2g+1. This is the sharp cost in the original sequential
proof, with no independence assumption on the actual y tuple. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupRelations

open Matrix RowSpanIncrement
open scoped BigOperators

variable {g : ℕ} {I J : Type}

abbrev Ref (g : ℕ) := Fin g × Fin 3

abbrev Old (t i : Fin g) := Fin t.val ⊕ Fin (if i < t then 2 else 0)
abbrev New (t i : Fin g) := Fin (if i=t then 3 else 1)

def oldRef (t i : Fin g) (a : Old t i) : Ref g := by
  rcases a with a|a
  · exact (⟨a.val,a.isLt.trans t.isLt⟩,0)
  · refine (i,⟨a.val+1,?_⟩)
    have h := a.isLt
    change a.val < (if i < t then 2 else 0) at h
    have hn : (if i < t then 2 else 0 : ℕ) ≤ 2 := by
      split_ifs <;> decide
    omega

def newRef (t i : Fin g) (a : New t i) : Ref g :=
  (t,⟨a.val,by
    have h := a.isLt
    change a.val < (if i=t then 3 else 1) at h
    have hn : (if i=t then 3 else 1 : ℕ) ≤ 3 := by
      split_ifs <;> decide
    omega⟩)

theorem oldRef_lt (t i : Fin g) (a : Old t i) : (oldRef t i a).1 < t := by
  rcases a with a|a
  · exact a.isLt
  · change i < t
    by_contra h
    have H := a.isLt
    change a.val < (if i < t then 2 else 0) at H
    have hz : (if i < t then 2 else 0 : ℕ)=0 := if_neg h
    omega

theorem newRef_time (t i : Fin g) (a : New t i) : (newRef t i a).1=t := rfl

theorem newRef_dir_injective (t i : Fin g) :
    Function.Injective (fun a : New t i => (newRef t i a).2) := by
  intro a b H
  apply Fin.ext
  exact congrArg (fun a : Fin 3 => a.val) H

noncomputable def row [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (a : Ref g) : I → ℂ :=
  (F a.2).mulVec (y a.1)

noncomputable def loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t i : Fin g) : ℕ :=
  Fintype.card (New t i)-increment (fun a => row F y (oldRef t i a))
    (fun a => row F y (newRef t i a))

theorem loss_le [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t i : Fin g) :
    loss F y t i ≤ if i=t then 3 else 1 := by
  unfold loss
  rw [Fintype.card_fin]
  exact Nat.sub_le _ _

noncomputable def stepLoss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) : ℕ :=
  ∑ i : Fin g,loss F y t i

theorem step_loss_bound [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) :
    stepLoss F y t ≤ g-1+loss F y t t := by
  classical
  unfold stepLoss
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
  have H : (∑ i ∈ Finset.univ.erase t,loss F y t i) ≤
      ∑ _i ∈ Finset.univ.erase t,(1:ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hn := Finset.ne_of_mem_erase hi
    simpa [hn] using loss_le F y t i
  have hsum : (∑ _i ∈ Finset.univ.erase t,(1 : ℕ))=g-1 := by simp
  rw [hsum] at H
  exact Nat.add_le_add_right H _

/-- Finite data plus genuine coefficient parameters of one actual
failed-row relation. No coefficient for the omitted row is added. -/
structure Relation [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) where
  k : ℕ
  ref : Fin k → Ref g
  omitted : Fin 3
  a : Fin k → ℂ
  past : ∀ j,(ref j).1 ≤ t
  not_omitted : ∀ j,ref j ≠ (t,omitted)
  eq_row : row F y (t,omitted)=fun i => ∑ j,a j*row F y (ref j) i
  cost : k+stepLoss F y t ≤ 2*g+1

set_option maxHeartbeats 1000000 in
/-- A bad step always has a genuine relation whose coefficient cost
plus ALL missing z rows is covered by the intrinsic 2g+1 rank
budget. This includes zero previous span and multiple failed blocks. -/
theorem exists_relation [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g)
    (hbad : 0 < stepLoss F y t) : Nonempty (Relation F y t) := by
  classical
  have hex : ∃ i : Fin g,0 < loss F y t i := by
    by_contra! H
    have H0 (i : Fin g) : loss F y t i=0 := by
      have hi := H i
      omega
    unfold stepLoss at hbad
    simp [H0] at hbad
  have hchoose : ∃ i : Fin g,0 < loss F y t i ∧
      (i=t ∨ loss F y t t=0) := by
    by_cases H : 0 < loss F y t t
    · exact ⟨t,H,Or.inl rfl⟩
    · obtain ⟨i,hi⟩ := hex
      exact ⟨i,hi,Or.inr (by omega)⟩
  obtain ⟨i,hi,hown⟩ := hchoose
  let V := fun a : Old t i => row F y (oldRef t i a)
  let W := fun a : New t i => row F y (newRef t i a)
  have hd : increment V W < Fintype.card (New t i) := by
    change 0 < Fintype.card (New t i)-increment V W at hi
    omega
  obtain ⟨S,l,hS,hl,a,b,he⟩ := deficient_relation V W hd
  let k := Fintype.card (Old t i ⊕ S)
  let e : Fin k ≃ Old t i ⊕ S := (Fintype.equivFin _).symm
  let ref0 : Old t i ⊕ S → Ref g :=
    Sum.elim (oldRef t i) (fun j => newRef t i j.val)
  let coeff0 : Old t i ⊕ S → ℂ := Sum.elim a b
  let ref : Fin k → Ref g := ref0 ∘ e
  let coeff : Fin k → ℂ := coeff0 ∘ e
  let omitted := (newRef t i l).2
  have hp (j : Fin k) : (ref j).1 ≤ t := by
    change (ref0 (e j)).1 ≤ t
    rcases e j with u|u
    · exact (oldRef_lt t i u).le
    · exact le_rfl
  have hne (j : Fin k) : ref j ≠ (t,omitted) := by
    change ref0 (e j) ≠ _
    rcases e j with u|u
    · intro H
      have hh := congrArg Prod.fst H
      exact (ne_of_lt (oldRef_lt t i u)) hh
    · intro H
      have hh : (newRef t i u.val).2=(newRef t i l).2 := congrArg Prod.snd H
      have H' := newRef_dir_injective t i hh
      exact hl (H' ▸ u.property)
  have hrel : row F y (t,omitted)=fun i => ∑ j,coeff j*row F y (ref j) i := by
    funext r
    have H := congrFun he r
    change row F y (t,omitted) r =
      ∑ j : Fin k,coeff0 (e j)*row F y (ref0 (e j)) r
    rw [e.sum_comp (fun j => coeff0 j*row F y (ref0 j) r),Fintype.sum_sum_type]
    exact H
  have hk : k=t.val+(if i < t then 2 else 0)+S.card := by
    simp [k,Old,Fintype.card_sum]
  have hcount : S.card+loss F y t i=if i=t then 3 else 1 := by
    have H := increment_le V W
    change S.card=increment V W at hS
    change S.card+(Fintype.card (New t i)-increment V W)=_
    rw [Fintype.card_fin]
    rw [Fintype.card_fin] at H
    omega
  have hstep := step_loss_bound F y t
  have hcost : k+stepLoss F y t ≤ 2*g+1 := by
    rcases hown with heq|hown
    · subst i
      simp at hk hcount
      have ht := t.isLt
      omega
    · by_cases heq : i=t
      · subst i
        omega
      · have hzero : S.card=0 := by
          rw [if_neg heq] at hcount
          omega
        have ht := t.isLt
        by_cases hlt : i < t <;> simp [hlt,hzero] at hk <;> omega
  exact ⟨⟨k,ref,omitted,coeff,hp,hne,hrel,hcost⟩⟩

/-- Diagonal coefficients of the actual relation. The omitted
coordinate is 1 and cannot appear on its own right hand side. -/
noncomputable def diagonalCoeff {k : ℕ} (t : Fin g)
    (ref : Fin k → Ref g) (omitted : Fin 3) (a : Fin k → ℂ) (l : Fin 3) : ℂ := by
  classical
  exact (if l=omitted then 1 else 0)-
    ∑ j,if ref j=(t,l) then a j else 0

theorem diagonal_nonzero {k : ℕ} (t : Fin g)
    (ref : Fin k → Ref g) (omitted : Fin 3) (a : Fin k → ℂ)
    (h : ∀ j,ref j ≠ (t,omitted)) :
    diagonalCoeff t ref omitted a ≠ 0 := by
  have H : diagonalCoeff t ref omitted a omitted=1 := by
    simp [diagonalCoeff,h]
  intro hz
  rw [hz] at H
  exact zero_ne_one H

#print axioms exists_relation
#print axioms step_loss_bound
#print axioms diagonal_nonzero

end ResearchVerification.Friedland.SquareH2.TripleGroupRelations
