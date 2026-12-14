import SparseProduct
import CoreSplit

/-! Check the original seed via sparse products. All inverses are checked
on one side. The checker never needs to evaluate a determinant or an
inverse in the Schur equations. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel LiteralParameterGlue Square61
open _root_.Friedland.Word.Sparse
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8500
local instance wordPrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
variable {u v w l b c r s q:ℕ}

def Product (A:Matrix (Fin u) (Fin v) F) (X:Matrix (Fin v) (Fin w) F)
    (Y:Matrix (Fin u) (Fin w) F) : Prop :=
  ∃ x t, decode w x = X ∧ Matches A x Y t

theorem Product.eq {A:Matrix (Fin u) (Fin v) F} {X:Matrix (Fin v) (Fin w) F}
    {Y:Matrix (Fin u) (Fin w) F} (h:Product A X Y) : A*X=Y := by
  obtain ⟨x,t,rfl,he⟩:=h
  exact sound_rows A x Y t he

def InvertibleRows (A:Matrix (Fin u) (Fin u) F) : Prop :=
  ∃ x t,Matches A x (1:Matrix (Fin u) (Fin u) F) t

theorem rows_unit {A:Matrix (Fin u) (Fin u) F} (h:InvertibleRows A) : IsUnit A := by
  obtain ⟨x,t,he⟩:=h
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse (sound_rows A x (1:Matrix (Fin u) (Fin u) F) t he)))

def LocalProducts (B:Matrix (Fin l) (Fin b) F) (W:Matrix (Fin l) (Fin c) F)
    (p:Fin b→Fin l) (j:Fin r→Fin l) (S:Matrix (Fin r) (Fin c) F) : Prop :=
  InvertibleRows (B.submatrix p id) ∧
  ∃ H:Matrix (Fin r) (Fin b) F, Product H (B.submatrix p id) (B.submatrix j id) ∧
    Product H (W.submatrix p id) (W.submatrix j id-S)

theorem schur_products_eq {B:Matrix (Fin l) (Fin b) F} {W:Matrix (Fin l) (Fin c) F}
    {p:Fin b→Fin l} {j:Fin r→Fin l} {S:Matrix (Fin r) (Fin c) F}
    (h:LocalProducts B W p j S) :
    IsUnit (B.submatrix p id) ∧ schurRows B W p j = S := by
  obtain ⟨hB,H,h₁,h₂⟩:=h
  have hb:=rows_unit hB
  refine ⟨hb,?_⟩
  rw [schurRows,← h₁.eq,Matrix.mul_assoc,← Matrix.mul_assoc (B.submatrix p id),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),Matrix.one_mul,h₂.eq,
    sub_sub_cancel]

def BlockProducts (a:ℕ) (C:Matrix (Fin s) (Fin c) F)
    (R:Fin q→Matrix (Fin r) (Fin c) F) : Prop :=
  ∃ (h:Fin a→ℕ) (n:ℕ),
    let T:=Σ i,Fin (h i)
    Nonempty (T ⊕ Fin n ≃ Fin c) ∧
    ∃ (top:T→Fin s) (cols:T→Fin c) (bot:Fin n→Fin q × Fin r)
      (x:Fin c→ℕ) (blocks:∀ i,Matrix (Fin (h i)) (Fin (h i)) F),
      C.submatrix top cols=Matrix.blockDiagonal' blocks ∧
      (∀ i,InvertibleRows (blocks i)) ∧
      (∃ t,Matches (C.submatrix (top ∘ (Fintype.equivFin T).symm) id)
        x (0:Matrix _ (Fin n) F) t) ∧
      InvertibleRows ((reduced C R).submatrix (fun i => Sum.inr (bot i)) id * decode n x)

theorem blocks_valid (a:ℕ) (C:Matrix (Fin s) (Fin c) F)
    (R:Fin q→Matrix (Fin r) (Fin c) F) (h:BlockProducts a C R) : CoreTest a C R := by
  obtain ⟨m,n,eq,top,cols,bot,x,M,hd,hm,⟨t,ht⟩,hu⟩:=h
  refine ⟨m,n,eq,top,cols,bot,decode n x,M,hd,fun i => rows_unit (hm i),?_,rows_unit hu⟩
  ext i j
  let e:=Fintype.equivFin (Σ i,Fin (m i))
  obtain ⟨k,rfl⟩:=e.symm.surjective i
  exact congrArg (fun A:Matrix _ (Fin n) F => A k j) (sound_rows _ x _ t ht)

def PackedSeed (a q h k n r seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q) : Prop :=
  let D:=input a q h k n seed hn hk
  let M:=fun j => localMatrix D (rep hnq j)
  let B:=fun j => border (b:=nb a h) (c:=nc a h) (M j)
  let W:=fun j => center (b:=nb a h) (c:=nc a h) (M j)
  ∃ (p:Fin n→Fin (nb a h)→Fin (nl a h k)) (j:Fin n→Fin r→Fin (nl a h k))
    (S:Fin n→Matrix (Fin r) (Fin (nc a h)) F),
    (∀ i,LocalProducts (B i) (W i) (p i) (j i) (S i)) ∧
    BlockProducts a (coreMatrix D) (fun i:Fin q =>
      S (slot hn i) * weightMatrix a h (fun x => (scaleInt i x:F)))

theorem packed_seed (a q h k n r seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q)
    (hP:PackedSeed a q h k n r seed hn hk hnq) :
    Smaller a q h k n r seed hn hk hnq := by
  obtain ⟨p,j,S,hS,hB⟩:=hP
  refine ⟨p,j,fun i => (schur_products_eq (hS i)).1,?_⟩
  have hs:=fun i => (schur_products_eq (hS i)).2
  simp_rw [hs]
  exact blocks_valid _ _ _ hB

def packedCheck (i:Fin 61) : Prop :=
  let f:=spec i
  let p:=(dimensions i).2.2.2
  PackedSeed f.a f.q f.h f.k f.n f.r f.seed p.1 p.2.1 p.2.2

theorem square_from_packed (H:∀ i,packedCheck i) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 :=
  square_from_blocks fun i => packed_seed _ _ _ _ _ _ _ _ _ _ (H i)
#print axioms schur_products_eq
#print axioms blocks_valid
#print axioms square_from_packed
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
