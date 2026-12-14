import PathOutputs
import PathLift
/-! In both orientations, prescribe the unprojected entries of the
additional direction on each basis column of the donor space. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {ι : Type} {n N F H k w e : ℕ}

def outputs (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) : Target low n (H+1) k w e t :=
  ((0,rawOutputs low t p E M D ε x),0)

def direction (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) :
    Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t :=
  (b.constr ℂ (fun i => outputs low t e p E M D ε (b i))).comp (extract low n (H+1) k w e t)

theorem column (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) (i : ι) :
    direction low t e p E M D ε b (put low n (H+1) k w e t (b i))=outputs low t e p E M D ε (b i) := by
  rw [direction,LinearMap.comp_apply,extract_put,Basis.constr_basis]

theorem compressed (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) :
    (project low n (H+1) k w e t).comp
      ((direction low t e p E M D ε b).comp (put low n (H+1) k w e t)) =
      arrayMap low t p E M D ε := by
  apply b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,column]
  exact (raw_read low t ht p E M D ε (b i)).trans (physical_eq low t ht p E he M D ε (b i))

theorem unbalanced (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ ε : ℂ, ε≠0 ∧ ε∉bad ∧
          ∀ (ι : Type) (b : Basis ι ℂ (Source n ((h-1)+1) k)),
          ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
            finrank ℂ (range (family low n ((h-1)+1) k w e t +
              θ • direction low t e p E M D ε b)) =
            min (finrank ℂ (Domain low n ((h-1)+1) k w e t))
                (finrank ℂ (Target low n ((h-1)+1) k w e t)) := by
  obtain ⟨p,E,M,D,hi,hu,hm,hker,hE,hall⟩ := both_orientations h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hker,hE,?_⟩
  intro low t ht bad hb
  obtain ⟨ε,hε,ha,hr⟩ := hall low t ht bad hb
  refine ⟨ε,hε,ha,?_⟩
  intro ι b
  apply full_pencil _ (arrayMap low t p E M D ε) _ _ bad hb
  · exact fun x => DFunLike.congr_fun (compressed low t ht p E hE M D ε b) x
  · have hp : h-1+1=h := by omega
    rw [hr,hp]
#print axioms column
#print axioms compressed
#print axioms unbalanced
end
end ResearchVerification.Friedland.RectH2.Chain
