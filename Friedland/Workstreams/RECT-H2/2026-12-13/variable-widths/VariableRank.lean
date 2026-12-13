import VariableRows
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
open scoped BigOperators
noncomputable section
variable {a g u d n : ℕ}
abbrev Used (a g : ℕ) {u : ℕ} (cnt : Fin u → ℕ) :=
  Σ b, Fin (min g (a*cnt b))

def quotient {cnt : Fin u → ℕ} (ha : 0<a) (r : Used a g cnt) : VariableIndex a cnt :=
  ⟨r.1,⟨r.2.val%a,Nat.mod_lt _ ha⟩,⟨r.2.val/a,by
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    exact lt_of_lt_of_le r.2.isLt ((min_le_right _ _).trans_eq (Nat.mul_comm a (cnt r.1)))⟩⟩

theorem quotient_inj {cnt : Fin u → ℕ} (ha : 0<a) :
    Function.Injective (quotient (g:=g) (cnt:=cnt) ha) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  have hb : b=c := congrArg Sigma.fst e
  subst c
  have hm : i.val%a=j.val%a := congrArg (fun r : VariableIndex a cnt => r.2.1.val) e
  have hd : i.val/a=j.val/a := congrArg (fun r : VariableIndex a cnt => r.2.2.val) e
  have h := Nat.div_add_mod i.val a
  rw [hm,hd,Nat.div_add_mod] at h
  exact congrArg (Sigma.mk b) (Fin.ext h.symm)

set_option maxHeartbeats 1300000 in
theorem variable_rank {cnt : Fin u → ℕ} (h : ∀ b,cnt b≤n) (ha : 0<a) (g : ℕ)
    (N : Fin n → Matrix (Fin d) (Fin u) ℂ)
    (hi : LinearIndependent ℂ (restricted h a N).row) :
    ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
      (∑ b,min g (a*cnt b)) ≤ (rectMatrix (fun i => blocks (L i)) N).rank := by
  classical
  let L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
    fun i r q => if i.val=r.val/a ∧ r.val%a=(Sum.elim Fin.val (fun _ => a) q.1)
      then 1 else 0
  let S := rectMatrix (fun i => blocks (L i)) N
  let p : Used a g cnt → Fin g × Fin u :=
    fun r => (⟨r.2.val,lt_of_lt_of_le r.2.isLt (min_le_left _ _)⟩,r.1)
  have he : (S.submatrix p id).row=(restricted h a N).row ∘ quotient ha := by
    funext r c
    change S (p r) c=restricted h a N (quotient ha r) c
    unfold restricted
    rw [Matrix.submatrix_apply]
    unfold S rectMatrix allRows
    simp only [rectMatrix,Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun w : ℂ => w*N i c.2 r.1) ?_
    change (if i.val=r.2.val/a ∧ r.2.val%a=c.1.val then (1 : ℂ) else 0)=_
    simp only [quotient,Fin.ext_iff,Fin.castLE,id_eq]
  have hr : LinearIndependent ℂ (S.submatrix p id).row := by
    rw [he]
    exact hi.comp _ (quotient_inj ha)
  have hs := Matrix.rank_submatrix_le S p id
  rw [hr.rank_matrix] at hs
  exact ⟨L,by simpa only [Used,Fintype.card_sigma,Fintype.card_fin] using hs⟩


set_option maxHeartbeats 1600000 in
theorem slots_variable (a g u d n : ℕ) (cnt : Fin u → ℕ) (ha : 0<a) (hg : 0<g)
    (hn₀ : 1≤n) (h : ∀ b,cnt b≤n) (hleft : a*(n-1)≤g*2) (hd : (∑ b,cnt b)≤d)
    (hr : a*d≤(∑ b,min g (a*cnt b))+(4*u+d)) :
    JointWitness.SlotData a g u d := by
  classical
  obtain ⟨slot⟩ : Nonempty (Sites cnt ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Sites,Fintype.card_sigma,Fintype.card_fin] using hd)
  let lam : Fin n → ℂ := fun i => (i.val : ℂ)+1
  have hi : Function.Injective lam := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℂ)+1=(j.val:ℂ)+1 from he)
  have hn (i) : lam i≠0 := by
    unfold lam
    exact_mod_cast Nat.succ_ne_zero i.val
  let N := TriangularRightChart.Nodes (Fin u) (Fin d)
  obtain ⟨v,hv,hv0,hvl⟩ := JointEvaluationChart.extend_nodes (J:=N) lam hi hn
  let y : N → ℂ := fun i => v (.inr i)
  let x := fun (b : Fin u) (i : Fin 4) => y (TriangularRightChart.highNode b i)
  let z := fun (l : Fin d) => y (TriangularRightChart.lowNode l)
  have e : TriangularRightChart.nodes x z=y := by
    funext t
    rcases t with ⟨b|l,j⟩
    · rfl
    · have hj : j=0 := Subsingleton.elim (α:=Fin 1) _ _
      subst j
      rfl
  have hx : Function.Injective (TriangularRightChart.nodes x z) := by
    rw [e]
    intro i j hij
    exact Sum.inr.inj (hv hij)
  have hz (t) : TriangularRightChart.nodes x z t ≠ 0 := by
    rw [e]
    exact hv0 _
  have hl (t i) : TriangularRightChart.nodes x z t≠lam i := by
    rw [e]
    intro he
    have h' := hv (show v (.inr t)=v (.inl i) from he.trans (hvl i).symm)
    cases h'
  obtain ⟨L,hrank⟩ := variable_rank h ha g _ (variable_rows h slot lam hi hn x z hx hl)
  obtain ⟨p,hreg,he⟩ := simultaneous x z (alloc slot) lam hx hz hl
  refine ⟨n,lam,hi,hn,L,hn₀,hg,hleft,p,hreg,?_⟩
  have hh := projected_dimension L lam p
  have eq : (fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))) =
      (fun i => explicitRight x z (alloc slot) (lam i)) := funext he
  simp only [actualMatrix,eq,Fintype.card_fin] at hh
  rw [← nullity,nodes]
  omega
end
end ResearchVerification.Friedland.RectH2.PoleCompression
