import PathEntries
import PathCoker
/-! Use the physical path lengths, signed endpoint, and projected outputs in
the combined rank statement. Coefficients are contracted with a row of the
input before applying the corresponding scalar path operation. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000
variable {n N F H k w d : ℕ}
abbrev Rows (n H w d : ℕ) := (Table (2*w) H × Table n H) × Row d

def physical (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) : Rows n (H+1) w d :=
  ((fun rj => ∑ i, shortSample low (isSecond rj.1) t (M (firstId rj.1) i)
      (M (secondId rj.1) i) (fill D rj.1 i) ε (coeff₀ p E x i rj.2)
      (coeff₁ p E (atRow x.1 i) rj.2) (x.1 (i,rj.2)) 1,
    fun ij => longSample low t (coeff₀ p E x ij.1 ij.2)
      (coeff₁ p E (atRow x.1 ij.1) ij.2) (x.1 ij) (p.l ij.1) 1),
    fun r => ∑ i, middleSample low t
      (if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)
      (D r i) ε (x.1 (i,Fin.last H)) 1)

theorem physical_eq (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    physical low t p E M D ε x = arrayMap low t p E M D ε x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    rcases rj with ⟨r,j⟩
    rw [actual_short low t ht,short_path low t ht]
    simp only [physical,short_sample low _ t ht,mul_one]
  · funext ij
    rcases ij with ⟨i,j⟩
    have h := congrFun (actual_long low t ht p E M D he ε x i) j
    simp only [physical,long_sample low t ht,mul_one]
    exact h.symm
  · funext r
    rw [actual_middle low t ht p E M D ε x r
      (fun i => if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (fun i => if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)]
    simp only [physical,middle_sample,mul_one]

theorem physical_rank (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ (ε : ℂ) (R : Source n ((h-1)+1) k →ₗ[ℂ] Rows n ((h-1)+1) w (e*w)),
          ε≠0 ∧ ε∉bad ∧ (∀ x, R x = physical low t p E M D ε x) ∧
          finrank ℂ (range R) = min ((h+k)*n) (h*n+2*h*w+e*w) := by
  obtain ⟨p,E,M,D,hi,hu,hm,hker,hE,hall⟩ := both_orientations h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hker,hE,?_⟩
  intro low t ht bad hb
  obtain ⟨ε,hε,ha,hr⟩ := hall low t ht bad hb
  exact ⟨ε,arrayMap low t p E M D ε,hε,ha,
    fun x => (physical_eq low t ht p E hE M D ε x).symm,hr⟩
#print axioms physical_eq
#print axioms physical_rank
end
end ResearchVerification.Friedland.RectH2.Chain
