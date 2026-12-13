import RowBands
namespace ResearchVerification.Friedland.SquareH2.RowBands
open Matrix SquareWidthAnchors DiagonalStack DiagonalStack.Gram DiagonalStack.Frozen
open _root_.Friedland.Word.Multiplication LiteralParameterGlue
noncomputable section
local instance prPoint : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def factor (c : Profile) (i : Fin (nl c.a c.h c.k)) : R :=
  if (c.a,c.m)=(11,441) then (i.val+2 : R)
  else if (c.a,c.m)=(9,217) ∨ (c.a,c.m)=(13,36) then (i.val+1 : R) else 1

def pointBlock (c : Profile) (hq : c.copies ≤ c.q) (t : Fin c.copies) :
    Matrix (Fin (nl c.a c.h c.k)) (Fin (nb c.a c.h+nc c.a c.h)) R :=
  fun i j => factor c i * localMatrix (reduced c) (Fin.castLE hq t) i j

theorem point_eq (c : Profile) (hq : c.copies ≤ c.q) (t : Fin c.copies) :
    pointBlock c hq t=block c hq t := by
  ext i j
  exact (Matrix.diagonal_mul (factor c) (localMatrix (reduced c) (Fin.castLE hq t)) i j).symm

def pointHead (c : Profile) (hq : c.copies ≤ c.q) (P : Factors c) (i : Fin c.copies) :=
  let B := border (pointBlock c hq i)
  let E := center (pointBlock c hq i)
  Eᵀ * (E - B * (P i * (Bᵀ * E)))

def pointTotal (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q)
    (P : Factors c) : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R :=
  normal (coreMatrix (reduced c)) + ∑ t : Fin c.copies,
    Matrix.of fun i j => (pointHead c hq P t) i j *
      ∑ b ∈ Finset.univ.filter (fun b => owner c hc b=t), wt c b i * wt c b j

theorem point_total_eq (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q)
    (P : Factors c) : pointTotal c hc hq P=rawTotal c hc hq P := by
  simp only [pointTotal,pointHead,point_eq,rawTotal,rawHead]

def PointChecks (c : Profile) (len : ℕ) : Prop :=
  ∃ hc : 1 ≤ c.copies, ∃ hq : c.copies ≤ c.q, ∃ P : Factors c,
    ∃ Q : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R,
      (∀ i,∀ j : Fin ((nb c.a c.h)/len+1),
        band (normal (border (pointBlock c hq i))) (P i) (j.val*len) len=true) ∧
      ∀ j : Fin ((nc c.a c.h)/len+1),band (pointTotal c hc hq P) Q (j.val*len) len=true

theorem point_checks (c : Profile) (len : ℕ) : PointChecks c len ↔ Banded c len := by
  simp only [PointChecks,Banded,point_eq,point_total_eq]

theorem exact_of_point (h : ∀ j : Fin 87, ∃ len,0 < len ∧ PointChecks (atIndex (index j)) len) :
    SquareOfficial.H2 := by
  apply exact_of_mixed
  intro j
  obtain ⟨len,hl,hh⟩ := h j
  exact .inr ⟨len,hl,(point_checks _ _).mp hh⟩

end
end ResearchVerification.Friedland.SquareH2.RowBands
