import FAV24ReceiverBlocks2039
import PacketReceiver
import PacketQuotient

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c : ℕ} {J : Type*} [Fintype J]

/-- A receiver slice of a true physical range can be tested by all
pure coordinate boxes. Actual columns are isolated by their owner tags. -/
theorem receiver_block_of_boxes2039
    (T : Matrix (TensorIndex a b c) J ℂ) (tag : J→Fin a) (g : Fin a)
    (support : ∀i j col,tag col≠i→T (i,j) col=0)
    (all : ∀v : Fin b→ℂ,∀w : Fin c→ℂ,
        Packet.box (Packet.axis g) v w∈T.mulVecLin.range) :
    Function.Surjective (receiverBlock2039 T tag g).mulVec := by
  classical
  intro f
  let x : Packet.Ambient a b c := ∑ j:Fin b×Fin c,
      f j • Packet.box (Packet.axis g) (Packet.axis j.1) (Packet.axis j.2)
  have hmem : x∈T.mulVecLin.range :=
    Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (all _ _))
  obtain ⟨v,hv⟩:=hmem
  refine ⟨v,?_⟩
  ext i
  have hh := congrFun hv (g,i)
  change T.mulVec v (g,i)=x (g,i) at hh
  have read : x (g,i)=f i := by
    rcases i with ⟨i,j⟩
    simp [x,Packet.box,Packet.axis,mul_ite]
    calc
      _ = ∑ x : Fin b×Fin c,if x=(i,j) then f x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rcases x with ⟨a,b⟩
        by_cases h₁:a=i <;> by_cases h₂:b=j <;> simp [h₁,h₂]
      _ = _ := by simp
  rw [read] at hh
  rw [←hh]
  change ∑ col,receiverBlock2039 T tag g i col*v col=
    ∑ col,T (g,i) col*v col
  apply Finset.sum_congr rfl
  intro col _
  by_cases h : tag col=g
  · simp [receiverBlock2039,h]
  · simp [receiverBlock2039,h,support g i col h]

/-- Reuse the original exact quotient/seat spanning theorem on the one
actual cofactor matrix. The final seat matrices are square true products,
so row/column surjectivity conversion has no extra rank hypothesis. -/
theorem receiver_of_true_seats2039 {k ell : ℕ}
    (T : Matrix (TensorIndex a b c) J ℂ) (tag : J→Fin a) (g : Fin a)
    (support : ∀i j col,tag col≠i→T (i,j) col=0)
    (P : Matrix (Fin b) (Fin k) ℂ) (Q : Matrix (Fin c) (Fin ell) ℂ)
    (killY : ∀v,Matrix.vecMul v P=0→∀w,Packet.box (Packet.axis g) v w∈T.mulVecLin.range)
    (killZ : ∀w,Matrix.vecMul w Q=0→∀v,Packet.box (Packet.axis g) v w∈T.mulVecLin.range)
    (split : ∃L : Matrix (Fin ell) (Fin c) ℂ, L*Q=1)
    (Y : Fin ell→Matrix (Fin k) (Fin b) ℂ) (Z : Fin ell→Matrix (Fin k) (Fin c) ℂ)
    (onSeat : ∀i j,Matrix.vecMul (Z i j) Q=(1:Matrix (Fin ell) (Fin ell) ℂ) i)
    (rank : ∀i,Function.Surjective (Y i*P).mulVec)
    (actual : ∀i j,Packet.box (Packet.axis g) (Y i j) (Z i j)∈T.mulVecLin.range) :
    Function.Surjective (receiverBlock2039 T tag g).mulVec := by
  apply receiver_block_of_boxes2039 T tag g support
  apply Packet.slot_rows T.mulVecLin.range (Packet.axis g) P Q killY killZ split Y Z
    onSeat
  · intro i
    exact Matrix.vecMul_surjective_iff_isUnit.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mp (rank i))
  · exact actual

#print axioms receiver_block_of_boxes2039
#print axioms receiver_of_true_seats2039
end
end RectangularH3.FA2039S
