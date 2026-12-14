import RectExact
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct RegularRightChart PoleCompression
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- The original coalesced prescription with the shared low-group degree budget.
No separate left genericity premise is needed when using SlotData. -/
theorem scaled_slots {a g u d n : ℕ} (hp : 0<n) (h3 : n≤3) (hg : 0<g)
    (hbudget : a*(n-1)≤g*2)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0)
    (L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ)
    (scale : Fin u → Fin n → ℂ) (hs : ∀ b i,scale b i≠0)
    (M : Fin u → Fin d → ℂ)
    (hm : a*d ≤ (rectMatrix (fun i => blocks (L i))
      (fun i => Matrix.of fun l b => scale b i * M b l)).rank + (4*u+d)) :
    JointWitness.SlotData a g u d := by
  classical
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
  simp only [hentry] at hRank
  obtain ⟨p,hreg,hnodes⟩ := simultaneous x z beta lam hx hz' hxl
  refine ⟨n,lam,hi,hn,L,hp,hg,hbudget,p,hreg,?_⟩
  have hh := projected_dimension (B:=Fin u) (D:=Fin d) L lam p
  have he : actualMatrix (B:=Fin u) (D:=Fin d) L lam p =
      rectMatrix T (fun i => explicitRight x z beta (lam i)) := by
    simp only [actualMatrix,hnodes,T]
  have hbound : a*d ≤ (actualMatrix (B:=Fin u) (D:=Fin d) L lam p).rank + (4*u+d) := by
    rw [he]
    exact hm.trans (Nat.add_le_add_right hRank _)
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  rw [← nullity,PoleCompression.nodes]
  omega

open FourierMatching in
theorem reverse_slots {a g u d : ℕ} (hg : 0<g) (ha : a ≤ 2*g) (hu : 0<u)
    (hcap : a*d ≤ g*u+(4*u+d))
    (h : realized a u d g 1 (min (d*a) (u*g))) : JointWitness.SlotData a g u d := by
  obtain ⟨z,μ,v,E,H,_,_,hz,_,_,_,_,_,hr⟩ := h
  let lam : Fin 2 → ℂ := fun i => (i.val:ℂ)+1
  have hi : Function.Injective lam := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℂ)+1=(j.val:ℂ)+1 from h)
  have hn (i) : lam i ≠ 0 := by
    change (i.val:ℂ)+1 ≠ 0
    exact_mod_cast Nat.succ_ne_zero i.val
  have hz' (b) : z b ≠ 0 := by
    intro he
    have h := hz b
    rw [he, zero_pow (by omega : u ≠ 0)] at h
    exact zero_ne_one h
  let C := fun (i : Fin 2) (j : Fin g) (t : Fin a) => μ t ^ (H j).val * v t i.val
  let L : Fin 2 → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
    fun i j s => Sum.elim (C i j) (fun _ => 0) s.1
  let w := fun (b : Fin u) (i : Fin 2) => z b ^ i.val
  let M := fun (b : Fin u) (l : Fin d) => z b ^ (E l).val
  apply scaled_slots (by decide) (by decide) hg (by omega) lam hi hn L w
    (fun b i => pow_ne_zero _ (hz' b)) M
  let R := rectMatrix (fun i => blocks (L i)) (fun i => Matrix.of fun l b => w b i * M b l)
  have he : K z μ 1 v E H = R.submatrix Prod.swap Prod.swap := by
    ext ⟨b,j⟩ ⟨l,t⟩
    change z b ^ (E l).val * μ t ^ (H j).val * poly (v t) 1 (z b) =
      ∑ i, C i j t * (w b i * M b l)
    have hp : poly (v t) 1 (z b) = ∑ i : Fin 2,v t i.val * z b ^ i.val := by
      unfold poly
      rw [Fin.sum_univ_eq_sum_range (fun k => v t k * z b ^ k) 2]
    rw [hp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [C,w,M]
    ring
  have hlow : min (d*a) (u*g) ≤ R.rank := by
    rw [← hr,he]
    exact Matrix.rank_submatrix_le _ _ _
  rw [Nat.mul_comm d a,Nat.mul_comm u g] at hlow
  change a*d ≤ R.rank + (4*u+d)
  omega

def Gate (a g u d : ℕ) : Prop :=
    (d*a ≤ u*g ∧ a ≤ g + Nat.gcd a g) ∨ (u*g ≤ d*a ∧ u ≤ d + Nat.gcd u d)

theorem two_poles {a g u d : ℕ} (hg : 0<g) (hga : g ≤ a) (ha : a ≤ 2*g)
    (hd : 0<d) (hdu : d ≤ u) (hcap : a*d ≤ g*u+(4*u+d)) (h : Gate a g u d) :
    JointWitness.SlotData a g u d := by
  apply reverse_slots hg ha (by omega) hcap
  apply FourierMatching.full_rank hd hdu hg hga
  rcases h with ⟨h,hg⟩|⟨h,hg⟩
  · left
    refine ⟨h,?_⟩
    rw [show Int.gcd (a:ℤ) (g:ℤ)=Nat.gcd a g from rfl]
    omega
  · right
    refine ⟨h,?_⟩
    rw [show Int.gcd (u:ℤ) (d:ℤ)=Nat.gcd u d from rfl]
    omega
#print axioms scaled_slots
#print axioms reverse_slots
#print axioms two_poles
end
end ResearchVerification.Friedland.RectH2.FourierPoles
