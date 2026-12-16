import MatchingOffWitness
import MatchingWeightedLift

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
open RectangularH3.MatchingCaseThree.Joint
noncomputable section

variable {a b r t q d n : ℕ}

def offLabel (e : Fin n ↪ Fin q) :
    (Fin t ⊕ Fin n × Fin t) ↪ (Fin t ⊕ Fin q × Fin t) :=
  (Function.Embedding.refl (Fin t)).sumMap (e.prodMap (Function.Embedding.refl (Fin t)))

def offCol (e : Fin n ↪ Fin q) : AssemblyDonorCol n t ↪ AssemblyDonorCol q t :=
  (Function.Embedding.refl (Fin t)).sumMap (e.prodMap (Function.Embedding.refl (Fin t ⊕ Unit)))

def offMatrix (G : Fin t ⊕ Fin q × Fin t ↪ Fin r) (u : Fin t) (e : Fin n ↪ Fin q) :
    Matrix (Fin n × Fin a) (AssemblyDonorCol q t) (MvPolynomial (PairVar a b r) ℂ) :=
  (assemblyDonorMatrix G u).submatrix (fun p => (e p.1, p.2)) id

theorem off_chart (G : Fin t ⊕ Fin q × Fin t ↪ Fin r) (u : Fin t) (e : Fin n ↪ Fin q)
    (ht : n*d+1≤t) (ha : a=t+d+1) :
    ∃ p : PairVar a b r → ℂ, Function.Surjective ((offMatrix G u e).map (eval p)).mulVec := by
  obtain ⟨p,hp⟩ := joint_witness_at_least (b:=a) (c:=b) ((offLabel e).trans G) u ht ha
  refine ⟨p, onto_from_embed _ (offCol e) ?_⟩
  have hE : (((offMatrix G u e).map (eval p)).submatrix id (offCol e)) =
      ((jointDMatrix (b:=a) (c:=b) ((offLabel e).trans G) u).map (eval p)) := by
    ext i j
    rcases i with ⟨i,x⟩
    rcases j with l|⟨k,l|_⟩
    · rfl
    · change eval p (if e i=e k then X (G (.inr (e k,l)),.inl x) else 0) =
        eval p (if k=i then X (G (.inr (e k,l)),.inl x) else 0)
      by_cases h : k=i
      · subst k
        simp
      · rw [if_neg (fun hE => h (e.injective hE).symm),if_neg h]
    · change eval p (if e i=e k then X (G (.inl u),.inl x) else 0) =
        eval p (if k=i then X (G (.inl u),.inl x) else 0)
      by_cases h : k=i
      · subst k
        simp
      · rw [if_neg (fun hE => h (e.injective hE).symm),if_neg h]
  rwa [hE]

#print axioms off_chart
end
end RectangularH3.Boundary.Matching
