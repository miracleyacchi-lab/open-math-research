import SplitR2BankRank172
import SplitR2UnitMiddle171
import SplitR2ProjectedAssembly172

namespace RectangularH3.SmallWide.Split171
open Matrix Submodule MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split172
noncomputable section

abbrev R2Poly := MvPolynomial (RawVar 593 66) ℂ

def r2AllMiddle (D : R2FrozenReceiverFrame)
    (S : ∀ j,R2FrozenSuccessorFrame j) (E : ∀ j,R2FrozenDonorFrame j) :
    R2Seat → Matrix (Fin 27) (Fin 27) R2Poly :=
  Sum.elim (unitPoly r2Block D) (fun j => r2NestedLiteral j (S j) D (E j))

theorem r2SuccessorSize (j : Fin 12) : (r2EmbeddingData j).s≤66 := by
  fin_cases j <;> decide +kernel

/-- This selector only depends on the successor width, not the seat,
its bank decomposition, or the eventual common raw point. -/
def r2SuccessorAtWidth (D : R2FrozenReceiverFrame) (n : ℕ)
    (hn : n≤66) (hcap : 66-n≤39) : Fin n ⊕ Fin (66-n) ≃ Fin 66 :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (s:=n) (t:=39)
    D (Nat.add_sub_of_le hn) hcap)

def r2FixedS (D : R2FrozenReceiverFrame) (j : Fin 12) : R2FrozenSuccessorFrame j :=
  r2SuccessorAtWidth D (r2EmbeddingData j).s (r2SuccessorSize j) (r2_embedding_ok j).width

theorem r2_fixed_disj (D : R2FrozenReceiverFrame) (j : Fin 12)
    (u : Fin (66-(r2EmbeddingData j).s)) (v : Fin 27) :
    outPart (r2FixedS D j) u≠outPart D v :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (s:=(r2EmbeddingData j).s)
    (t:=39) D (Nat.add_sub_of_le (r2SuccessorSize j)) (r2_embedding_ok j).width) u v

/-- One middle tuple for every one of receiver 2's 39 actual matrices,
with arbitrary additional nonzero polynomial guards. The chosen frames
are fixed before the common tuple is selected. -/
theorem r2_all_middle_common (D : R2FrozenReceiverFrame)
    (S : ∀ j,R2FrozenSuccessorFrame j) (E : ∀ j,R2FrozenDonorFrame j)
    (hS : ∀ j u v,outPart (S j) u≠outPart D v)
    (den : R2Poly) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r2AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r2AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r2Block D s
  | inr j =>
    obtain ⟨p,hp⟩ := r2_nested_literal_local j (S j) D (E j) (hS j)
    change ∃ x, Function.Surjective (((r2NestedLiteral j (S j) D (E j)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

theorem r2_projected_common (D : R2FrozenReceiverFrame)
    (S : ∀ j,R2FrozenSuccessorFrame j) (E : ∀ j,R2FrozenDonorFrame j)
    (hS : ∀ j u v,outPart (S j) u≠outPart D v)
    (den : R2Poly) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      span ℂ (Set.range (fun j : R2Seat × Fin 27 =>
        pair (((r2AllMiddle D S E j.1).map (eval x)).col j.2) (axis (r2SlotsEquiv j.1))))=⊤ := by
  obtain ⟨x,hx,h⟩ := r2_all_middle_common D S E hS den hd
  exact ⟨x,hx,r2_projected_full (fun s => (r2AllMiddle D S E s).map (eval x)) h⟩

theorem r2_projected_common_fixed (D : R2FrozenReceiverFrame)
    (E : ∀ j,R2FrozenDonorFrame j) (den : R2Poly) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      span ℂ (Set.range (fun j : R2Seat × Fin 27 =>
        pair (((r2AllMiddle D (r2FixedS D) E j.1).map (eval x)).col j.2) (axis (r2SlotsEquiv j.1))))=⊤ :=
  r2_projected_common D (r2FixedS D) E (r2_fixed_disj D) den hd

#print axioms r2_projected_common_fixed
#print axioms r2_all_middle_common
#print axioms r2_projected_common
end
end RectangularH3.SmallWide.Split171
