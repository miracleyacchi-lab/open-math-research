import Head13Reduction
import RectProduct
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix HeadCoreFiniteKernel
open _root_.Friedland.Word.Multiplication.RectProduct
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- Data for the local products. All words may be untrusted. Each digit
is clipped inside the verifier, before it is cast into the field. -/
structure HeadWords where
  U : Fin 8 → Fin 471 → ℕ
  V : Fin 8 → Fin 471 → ℕ
  R : Fin 8 → Fin 637 → ℕ
  Z : Fin 459 ⊕ Fin 8 × Fin 55 → ℕ

def wordTest {k l : Type} [Fintype k] {n : ℕ}
    (A : Matrix k l F) (w : k → ℕ) (Y : Matrix (Fin n) l F) :=
  ∀ i, check (A.transpose i) w (Y.transpose i)=true

def wordConditions (D : Data) (w : HeadWords) : Prop :=
  let A := fun i : Fin 8 => modM (localMatrix (a:=13) (h:=7) (k:=17) D i)
  let C := modM (coreMatrix (a:=13) (q:=8) (h:=7) (k:=17) D)
  let R := fun i => (unpacked 55 (w.R i)).transpose
  let B := fun i => border (b:=416) (c:=637) (A i)
  let L := fun i => center (b:=416) (c:=637) (A i)
  (∀ i, wordTest (B i) (w.U i) (1 : Matrix (Fin 416) (Fin 416) F)) ∧
  (∀ i, wordTest (B i) (w.V i) (0 : Matrix (Fin 55) (Fin 416) F)) ∧
  (∀ i, wordTest (L i) (w.V i) (R i)) ∧
  wordTest (reduced C R) w.Z (1 : Matrix (Fin 637) (Fin 637) F)

theorem certificate_of_words (D : Data) (w : HeadWords) (h : wordConditions D w) :
    Certificate 13 8 7 17 D := by
  obtain ⟨hu,hv,hr,hz⟩ := h
  refine ⟨fun i => (unpacked 416 (w.U i)).transpose,fun i => (unpacked 55 (w.V i)).transpose,
    fun i => (unpacked 55 (w.R i)).transpose,(unpacked 637 w.Z).transpose,?_,?_,?_,?_⟩
  · exact fun i => left_product _ _ _ (show Fintype.card (Fin 471) ≤ 2048 by simp) (hu i)
  · exact fun i => left_product _ _ _ (show Fintype.card (Fin 471) ≤ 2048 by simp) (hv i)
  · exact fun i => left_product _ _ _ (show Fintype.card (Fin 471) ≤ 2048 by simp) (hr i)
  · exact left_product _ _ _ (show Fintype.card (Fin 459 ⊕ Fin 8 × Fin 55) ≤ 2048 by simp) hz

theorem width_of_words (w : HeadWords) (h : wordConditions HeadCoreAnchor13_23.data w) :
    SquareWidthAnchors.BoundedSquare 13 23 :=
  reduce13 (certificate_of_words _ w h)
#print axioms width_of_words
end
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
