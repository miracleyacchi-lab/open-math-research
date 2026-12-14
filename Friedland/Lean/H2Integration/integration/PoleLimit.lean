import SharedComplete
import SharedCauchy

/-! The actual Cauchy form of the low-branch Fourier rank. The same
matrix R is used at every pole, and every input column is rescaled
by the nodal polynomial exactly once. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix OrderedPathWitness
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

variable {a g b e m:ℕ}

def limitMatrix (M:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (lam:Fin (m+1)→ℂ) (x:Fin e→ℂ) :
    Matrix (Fin g × Fin b) (Fin a × Fin e) ℂ :=
  fun u v => ∑ t,M t u.1 v.1*(R u.2 v.2/(x v.2-lam t))

theorem realize_low_series (C:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (lam:Fin (m+1)→ℂ) (x:Fin e→ℂ)
    (hi:Function.Injective lam) (hx:∀ l t,x l≠lam t) :
    ∃ M:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ,
      (lowSeries C R x).rank≤(limitMatrix M R lam x).rank := by
  obtain ⟨M,s,_,hs⟩:=cauchy_table lam hi x hx (fun k o i => C k o i) (fun j l => R j l)
  let N:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ:=fun t o i => M t o i
  let D:Matrix (Fin a × Fin e) (Fin a × Fin e) ℂ:=diagonal (fun u => s u.2)
  have h:lowSeries C R x = limitMatrix N R lam x * D:=by
    ext u v
    unfold D
    rw [Matrix.mul_diagonal]
    exact (hs u.1 v.1 u.2 v.2).symm
  exact ⟨N,by rw [h];exact Matrix.rank_mul_le_left _ _⟩

theorem separated_cubes {I:Type} [Fintype I] (avoid:Set ℂ) (hs:avoid.Finite) :
    ∃ y:I→ℂ,Function.Injective y ∧ Function.Injective (fun i => y i^3) ∧
      (∀ i,y i≠0) ∧ ∀ i,y i∉avoid := by
  obtain ⟨z,hz,h⟩:=disjoint_values (I:=I) ({0} ∪ (fun t:ℂ => t^3) '' avoid)
    ((Set.finite_singleton _).union (hs.image _))
  have hx (i:I):∃ w:ℂ,w^3=z i:=IsAlgClosed.exists_pow_nat_eq (z i) (by decide : 0<(3:ℕ))
  choose y hy using hx
  have hi:Function.Injective (fun i => y i^3):=by simpa only [hy] using hz
  refine ⟨y,fun _ _ he => hi (congrArg (fun v:ℂ => v^3) he),hi,?_,?_⟩
  · intro i he
    apply h i
    left
    change z i=0
    rw [← hy,he,zero_pow (by decide : (3:ℕ)≠0)]
  · exact fun i ht => h i (.inr ⟨y i,ht,hy i⟩)

theorem low_limit_rank (d:ℕ) (hd:0<d) (ha:0<a) (hb:0<b) (hag:a≤g) (hbe:b≤e) :
    ∃ (w:ℕ) (M:Fin (w+1)→Matrix (Fin g) (Fin a) ℂ)
      (R:Matrix (Fin b) (Fin e) ℂ) (lam:Fin (w+1)→ℂ) (x:Fin e→ℂ),
      (w+1)*a≤(d+1)*(a+g) ∧ Function.Injective lam ∧
      Function.Injective (fun i => lam i^3) ∧ (∀ i,lam i≠0) ∧
      Function.Injective x ∧ (∀ i,x i≠0) ∧ (∀ i j,x i≠lam j) ∧
      min (a*e) (g*b) ≤ (limitMatrix M R lam x).rank := by
  obtain ⟨w,hw,hw'⟩:=power_budget d hd ha hag
  obtain ⟨C,R,x,hx,hn,hr⟩:=low_series_rank ha hb hag hbe hw
  obtain ⟨lam,hl,hl',hz,h⟩:=separated_cubes (I:=Fin (w+1)) _ (Set.finite_range x)
  have he:∀ i j,x i≠lam j:=fun i j hij => h j ⟨i,hij⟩
  obtain ⟨M,hM⟩:=realize_low_series C R lam x hl he
  exact ⟨w,M,R,lam,x,hw',hl,hl',hz,hx,hn,he,hr.symm.le.trans hM⟩
#print axioms realize_low_series
#print axioms separated_cubes
#print axioms low_limit_rank
end
end ResearchVerification.Friedland.RectH2.CommonFloor
