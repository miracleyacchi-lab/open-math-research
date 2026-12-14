import ActualCauchy
import QuarticReal

namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct RegularRightChart
open scoped BigOperators
noncomputable section

/-- At most three poles. Each high right row has one common vector, with
independent nonzero scalars at the poles. -/
def ScaledData (a g u d : ℕ) : Prop :=
  ∃ n : ℕ, 0<n ∧ n≤3 ∧ ∃ lam : Fin n → ℂ, Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
    LeftOpen (B:=Fin u) (D:=Fin d) L lam ∧
  ∃ scale : Fin u → Fin n → ℂ, (∀ b i, scale b i ≠ 0) ∧
  ∃ M : Fin u → Fin d → ℂ,
    a*d ≤ (rectMatrix (fun i => blocks (L i))
      (fun i => Matrix.of fun l b => scale b i * M b l)).rank + (4*u+d)

set_option maxHeartbeats 1200000 in
theorem realize (a g u d : ℕ) (H : ScaledData a g u d) : ChartData a g u d := by
  classical
  obtain ⟨n,hp,h3,lam,hi,hn,L,ho,scale,hs,M,hm⟩ := H
  obtain ⟨v,hv,hv0,hvl⟩ := JointEvaluationChart.extend_nodes (J:=Unit) lam hi hn
  let z0 := v (.inr ())
  have hz0 : z0 ≠ 0 := hv0 _
  have hz (i) : z0≠lam i := by
    intro h
    have e := hv (show v (.inr ())=v (.inl i) from h.trans (hvl i).symm)
    cases e
  obtain ⟨f,beta,hf,hd,he⟩ := PoleQuartic.coalesced_right_prescription
    n hp h3 lam hi hn z0 hz scale hs M ∅ Set.finite_empty
  have h0 (b) : (f b).eval 0≠0 := (hf b).2.2.2.1 0 (by simp)
  have h1 (b) : (f b).eval z0≠0 := (hf b).2.2.2.1 z0 (by simp)
  have h2 (b i) : (f b).eval (lam i)≠0 := by
    rw [(hf b).2.2.1 i]
    exact div_ne_zero (hn i) (mul_ne_zero (sub_ne_zero.mpr (hz i)) (hs b i))
  let T := fun i => blocks (L i)
  obtain ⟨x,z,V,hx,hz',hxl,hV,hRank⟩ :=
    TriangularRightChart.actual_rank_of_coalesced T f lam beta z0 hz0 hz
      (fun b => (hf b).1) (fun b => (hf b).2.1) (fun b => (hf b).2.2.2.2)
      h0 h2 h1 hd
  have e : PoleFinitePerturbation.repairMatrix T f lam beta (fun _ => z0) =
      rectMatrix T (fun i => Matrix.of fun l b => scale b i * M b l) := by
    ext q t
    simp only [PoleFinitePerturbation.repairMatrix,PoleFinitePerturbation.rightValue,
      rectMatrix,Matrix.of_apply,he]
  rw [e] at hRank
  have hx' (b) : Function.Injective (x b) := by
    intro i j hij
    have hh : TriangularRightChart.highNode (L:=Fin d) b i =
      TriangularRightChart.highNode b j := hx hij
    exact Fin.ext (congrArg (fun s : TriangularRightChart.Nodes (Fin u) (Fin d) => s.2.val) hh)
  have hentry := fun i => TriangularRightChart.selected_pole_entry x z beta V hV hx'
    (fun b j => hz' (TriangularRightChart.highNode b j))
    (fun l => hz' (TriangularRightChart.lowNode l)) (lam i)
    (fun b j => hxl (TriangularRightChart.highNode b j) i)
    (fun l => hxl (TriangularRightChart.lowNode l) i)
  refine ⟨n,lam,hi,hn,L,ho,x,z,beta,hx,hz',hxl,?_⟩
  simp only [hentry] at hRank
  exact hm.trans (Nat.add_le_add_right hRank _)

theorem of_scaled (a g u d b T q p : ℕ) (hpq : p≤q)
    (hq : q=5*a+2*g) (hb : b=3*a+g)
    (hp : p=4*u+d) (hT : T=3*u+d) (h : ScaledData a g u d) :
    PartialTangent.Witness b T q p :=
  of_rank a g u d b T q p hpq hq hb hp hT (realize a g u d h)

end
end ResearchVerification.Friedland.RectH2.PoleCompression
