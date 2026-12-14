import Compression

namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct RegularRightChart TriangularRightChart
open scoped BigOperators
noncomputable section
variable {A G B D I : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype I]

def explicitRight (x : B → Fin 4 → ℂ) (z : D → ℂ) (beta : B → D → ℂ) (u : ℂ) :
    Matrix D B ℂ := fun d b =>
  let f := Lagrange.nodal Finset.univ (x b)
  beta b d*u*f.eval (z d)/((z d-u)*f.eval u)

theorem simultaneous (x : B → Fin 4 → ℂ) (z : D → ℂ) (beta : B → D → ℂ) (lam : I → ℂ)
    (hi : Function.Injective (TriangularRightChart.nodes x z))
    (hn : ∀ n,TriangularRightChart.nodes x z n ≠ 0) (hl : ∀ n i,TriangularRightChart.nodes x z n ≠ lam i) :
    ∃ p : Param (paths B D) → ℂ, MvPolynomial.eval p (jointRegular (paths B D) lam) ≠ 0 ∧
      ∀ i,across (actualPoleMoment (paths B D) p (lam i))=explicitRight x z beta (lam i) := by
  have hx (b : B) : Function.Injective (x b) := by
    intro j k e
    have h : highNode (L:=D) b j=highNode b k := hi e
    exact Fin.ext (congrArg (fun s : TriangularRightChart.Nodes B D => s.2.val) h)
  have hx0 (b : B) (i : Fin 4) : x b i ≠ 0 := hn (highNode b i)
  have hz0 (d : D) : z d ≠ 0 := hn (lowNode d)
  obtain ⟨V,hV⟩ := TriangularRightChart.exists_inverse x z beta hx hx0 hz0
  let p : Param (paths B D) → ℂ :=
    Sum.elim (TriangularRightChart.nodes x z) (fun q => weights beta q.1 q.2)
  have hv : V*evaluation (paths B D) 0 (node (paths B D) p) (weight (paths B D) p)=1 := hV
  have hr : MvPolynomial.eval p (regularPoly (paths B D)) ≠ 0 :=
    (regular_iff _ _).mpr ⟨hn,hi,Matrix.det_ne_zero_of_left_inverse hv⟩
  have he : canonicalInverse (paths B D) p=V := (canonical_unique _ p hr V hv).symm
  refine ⟨p,(joint_iff _ _ _).mpr ⟨hr, fun i => (regularPole_iff _ _ _).mpr
    ⟨hr,fun n => hl n i⟩⟩,?_⟩
  intro i
  ext d b
  unfold actualPoleMoment
  rw [he]
  exact selected_pole_entry x z beta V hV hx hx0 hz0 (lam i)
    (fun b j => hl (highNode b j) i) (fun l => hl (lowNode l) i) b d

def rectMatrix (L : I → Matrix G A ℂ) (N : I → Matrix D B ℂ) :
    Matrix (G × B) (A × D) ℂ :=
  Matrix.of fun r c => ∑ i, L i r.1 c.1 * N i c.2 r.2

def actualMatrix (L : I → Matrix G (Input (paths A G)) ℂ) (lam : I → ℂ)
    (p : Param (paths B D) → ℂ) :=
  rectMatrix (fun i => blocks (L i))
    (fun i => across (actualPoleMoment (paths B D) p (lam i)))

theorem action (L : I → Matrix G (Input (paths A G)) ℂ) (lam : I → ℂ)
    (p : Param (paths B D) → ℂ) (v : A × D → ℂ) :
    actualMatrix L lam p *ᵥ v=projected L lam p (Matrix.of fun a d => v (a,d)) := by
  funext r
  rcases r with ⟨g,b⟩
  rw [projected_apply L lam p (Matrix.of fun a d => v (a,d)) g b]
  simp only [actualMatrix,rectMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.of_apply]
  ring

theorem projected_dimension (L : I → Matrix G (Input (paths A G)) ℂ) (lam : I → ℂ)
    (p : Param (paths B D) → ℂ) :
    (actualMatrix L lam p).rank + finrank ℂ (LinearMap.ker (projected L lam p)) =
      Fintype.card A * Fintype.card D := by
  have e : LinearMap.range (actualMatrix L lam p).mulVecLin =
      LinearMap.range (projected L lam p) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨fun a d => v (a,d),(action L lam p v).symm⟩
    · rintro ⟨Z,rfl⟩
      exact ⟨fun t => Z t.1 t.2,action L lam p (fun t => Z t.1 t.2)⟩
  change finrank ℂ (LinearMap.range (actualMatrix L lam p).mulVecLin)+_ = _
  rw [e,LinearMap.finrank_range_add_finrank_ker,Module.finrank_matrix,Module.finrank_self,mul_one]

end
end ResearchVerification.Friedland.RectH2.PoleCompression

namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct RegularRightChart
open scoped BigOperators
noncomputable section

def ChartData (a g u d : ℕ) : Prop :=
  ∃ n : ℕ, ∃ lam : Fin n → ℂ, Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
    LeftOpen (B:=Fin u) (D:=Fin d) L lam ∧
  ∃ x : Fin u → Fin 4 → ℂ, ∃ z : Fin d → ℂ, ∃ beta : Fin u → Fin d → ℂ,
    Function.Injective (TriangularRightChart.nodes x z) ∧
    (∀ n,TriangularRightChart.nodes x z n ≠ 0) ∧
    (∀ n i,TriangularRightChart.nodes x z n ≠ lam i) ∧
    a*d ≤ (rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight x z beta (lam i))).rank + (4*u+d)

theorem of_chart (a g u d : ℕ) (H : ChartData a g u d) : ReducedData a g u d := by
  obtain ⟨n,lam,hi,hn,L,ho,x,z,beta,hx,hz,hp,h⟩ := H
  obtain ⟨p,hreg,he⟩ := simultaneous x z beta lam hx hz hp
  refine ⟨n,lam,hi,hn,L,ho,p,hreg,?_⟩
  have hh := projected_dimension L lam p
  have e : (fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))) =
      (fun i => explicitRight x z beta (lam i)) := funext he
  simp only [actualMatrix,e,Fintype.card_fin] at hh
  omega

theorem of_rank (a g u d b T q p : ℕ) (hpq : p≤q)
    (hq : q=5*a+2*g) (hb : b=3*a+g)
    (hp : p=4*u+d) (hT : T=3*u+d) (h : ChartData a g u d) :
    PartialTangent.Witness b T q p :=
  JointWitness.of_data a g u d b T q p hpq hq hb hp hT
    ((reduce a g u d).mp (of_chart a g u d h))

end
end ResearchVerification.Friedland.RectH2.PoleCompression
