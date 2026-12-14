import CoreCompression
import Square61

/-! Certificates in the original block-nullspace format. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7700
local instance splitPrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

variable {q c s r : ℕ}
def CoreTest (a : ℕ) (C : Matrix (Fin s) (Fin c) F)
    (R : Fin q → Matrix (Fin r) (Fin c) F) : Prop :=
  ∃ (h : Fin a → ℕ) (n : ℕ),
    let T := Σ i, Fin (h i)
    Nonempty (T ⊕ Fin n ≃ Fin c) ∧
    ∃ (top : T → Fin s) (cols : T → Fin c)
      (bot : Fin n → Fin q × Fin r) (K : Matrix (Fin c) (Fin n) F)
      (blocks : ∀ i, Matrix (Fin (h i)) (Fin (h i)) F),
      C.submatrix top cols = Matrix.blockDiagonal' blocks ∧
      (∀ i, IsUnit (blocks i)) ∧ C.submatrix top id * K = 0 ∧
      IsUnit ((reduced C R).submatrix (fun i => Sum.inr (bot i)) id * K)

theorem compress (a : ℕ) (C : Matrix (Fin s) (Fin c) F)
    (R : Fin q → Matrix (Fin r) (Fin c) F) (H : CoreTest a C R) :
    ∃ e : Fin c → Fin s ⊕ Fin q × Fin r, IsUnit ((reduced C R).submatrix e id) := by
  obtain ⟨h,n,⟨split⟩,top,cols,bot,K,M,hd,hm,hk,hr⟩:=H
  apply eliminate_core C R split top bot (selectRows cols).transpose K _ hk hr
  have he : C.submatrix top id * (selectRows cols).transpose = C.submatrix top cols := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,select_mul]
    rfl
  rw [he,hd]
  exact (Pi.isUnit_iff.mpr hm).map (Matrix.blockDiagonal'RingHom (fun i => Fin (h i)) F)

def Smaller (a q h k n r seed : ℕ) (hn : 0<n) (hk : k≤a) (hnq : n≤q) : Prop :=
  let D := input a q h k n seed hn hk
  let M := fun j => localMatrix D (rep hnq j)
  let B := fun j => border (b:=nb a h) (c:=nc a h) (M j)
  let W := fun j => center (b:=nb a h) (c:=nc a h) (M j)
  ∃ (p : Fin n → Fin (nb a h) → Fin (nl a h k)) (j : Fin n → Fin r → Fin (nl a h k)),
    (∀ t, IsUnit ((B t).submatrix (p t) id)) ∧
    CoreTest a (coreMatrix D) (fun i : Fin q =>
      let t := slot hn i
      schurRows (B t) (W t) (p t) (j t) *
        weightMatrix a h (fun x => (scaleInt i x : F)))

theorem smaller_seed (a q h k n r seed : ℕ) (hn : 0<n) (hk : k≤a) (hnq : n≤q)
    (H : Smaller a q h k n r seed hn hk hnq) : SeedMinors a q h k n r seed hn hk hnq := by
  obtain ⟨p,j,hp,hc⟩ := H
  obtain ⟨e,he⟩ := compress a _ _ hc
  exact ⟨p,j,e,hp,he⟩

open Square61
def checkCore (i : Fin 61) : Prop :=
  let f := spec i
  let p := (dimensions i).2.2.2
  Smaller f.a f.q f.h f.k f.n f.r f.seed p.1 p.2.1 p.2.2

theorem square_from_blocks (H : ∀ i,checkCore i) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 :=
  square_from_minors fun i => smaller_seed _ _ _ _ _ _ _ _ _ _ (H i)
#print axioms compress
#print axioms smaller_seed
#print axioms square_from_blocks
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
