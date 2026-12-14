import Joint61
import SpectralLine
import AntiProject

/-! Rectangular chain charts over the definitions already imported by the joined square and rectangular statements. -/

section
/- ThirdPole -/
/-! §5: one quartic chart for three powers in the spectral basis.
The left matrices remain fixed throughout the separation of nodes. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments PoleQuartic PoleFinitePerturbation
noncomputable section
set_option maxHeartbeats 2500000
variable {A G B L : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
  [DecidableEq B] [DecidableEq L]

def spectralSum (M : Fin 3 → G → A → ℂ) (η : B → ℂ)
    (E : B → L → ℂ) (t : ℕ) : Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i : Fin 3, M i q.1 p.1 * (η q.2 ^ (![0,1,t+2] i) * E q.2 p.2)

theorem three_powers (M : Fin 3 → G → A → ℂ) (η : B → ℂ) (hη : ∀ b, η b ≠ 0)
    (E : B → L → ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i, lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ),
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (spectralSum M η E t).rank ≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : Fin 3,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  let a (b : B) (i : Fin 3) := η b ^ (![0,1,t+2] i)
  have ha (b : B) (i : Fin 3) : a b i ≠ 0 := pow_ne_zero _ (hη b)
  obtain ⟨f,beta,hf,hd,hval⟩ := coalesced_right_prescription 3 (by decide) le_rfl
    lam hl hl0 z0 hz a ha E ∅ Set.finite_empty
  have hfl (b : B) (i : Fin 3) : (f b).eval (lam i)≠0 := by
    rw [(hf b).2.2.1 i]
    exact div_ne_zero (hl0 i) (mul_ne_zero (sub_ne_zero.mpr (hz i)) (ha b i))
  have hzero (b : B) : (f b).eval 0 ≠ 0 := (hf b).2.2.2.1 0 (by simp)
  have hz' (b : B) : (f b).eval z0 ≠ 0 := (hf b).2.2.2.1 z0 (by simp)
  have hm : repairMatrix M f lam beta (fun _ => z0)=spectralSum M η E t := by
    ext q p
    exact Finset.sum_congr rfl fun i _ => congrArg (M i q.1 p.1 * ·) (hval q.2 p.2 i)
  refine ⟨beta,?_⟩
  rw [← hm]
  exact actual_rank_of_coalesced M f lam beta z0 hz0 hz
    (fun b => (hf b).1) (fun b => (hf b).2.1) (fun b => (hf b).2.2.2.2)
    hzero hfl hz' hd
#print axioms three_powers
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
end

section
/- PoleBridge -/
section
/- Donor.lean -/
/-! The normalized column for an unowned high node is the residue
of the pole formula. Work with the actual inverse of the nodal chart. -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments Polynomial
noncomputable section
set_option maxHeartbeats 1700000
variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def residue (x : Fin 5 → ℂ) (j : Fin 5) :=
  (x j)⁻¹*(Lagrange.nodal (Finset.univ.erase j) x).eval (x j)
theorem residue_ne (x : Fin 5 → ℂ) (hx : Function.Injective x)
    (hx0 : ∀ i,x i≠0) (j : Fin 5) : residue x j ≠ 0 := by
  apply mul_ne_zero (inv_ne_zero (hx0 j))
  apply Lagrange.eval_nodal_not_at_node
  intro i hi h
  exact (Finset.mem_erase.mp hi).1 (hx h.symm)

theorem normalized_donor_data
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i≠0)
    (hz0 : ∀ l i,z l i≠0) (b : B) (j : Fin 5)
    (hne : ∀ l i,z l i≠x b j) :
    let r := residue (x b) j
    let v := fun n => V n (highNode b j)*r
    r≠0 ∧ (∀ c,v (highNode c 4)=if c=b then 1 else 0) ∧
      (∀ l i,lowValue v l (z l i)=
        1*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i)))*(z l i-x b j)⁻¹) := by
  classical
  let P := Lagrange.nodal (Finset.univ.erase j) (x b)
  have hd : P.natDegree=4 := by simp [P,Finset.card_erase_of_mem]
  have hm : P.Monic := by
    unfold P Lagrange.nodal
    exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hp : P.coeff 4=1 := by rw [← hd];exact hm
  let rhs : Nodes B L → ℂ := fun n => if n=highNode b j then residue (x b) j else 0
  have hr (c : B) (i : Fin 5) : rhs (highNode c i)=
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0) := by
    by_cases hc : c=b
    · subst c
      by_cases hi : i=j
      · subst i;simp [rhs,residue,P]
      have hv : P.eval (x b i)=0 := Lagrange.eval_nodal_at_node
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
      have hn : highNode (L:=L) b i ≠ highNode b j := by
        intro h
        exact hi (eq_of_heq (Sigma.mk.inj h).2)
      simp [rhs,hv,hn]
    have hn : highNode (L:=L) c i ≠ highNode b j := by
      intro h
      exact hc (Sum.inl.inj (congrArg Sigma.fst h))
    simp [rhs,hc,hn]
  obtain ⟨hh,hl⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P hd.le rhs hr
  have eq : V.mulVec rhs = fun n => V n (highNode b j)*residue (x b) j := by
    funext n
    simp [Matrix.mulVec,dotProduct,rhs]
  rw [eq] at hh hl
  refine ⟨residue_ne (x b) (hx b) (hx0 b) j,?_,?_⟩
  · intro c
    have h := hh c 4
    rw [show (4 : Fin 5).val=4 by decide,hp] at h
    exact h
  intro l i
  rw [hl]
  have h0 : rhs (lowNode l i)=0 := by
    apply if_neg
    intro h
    have he : (Sum.inr l : B ⊕ L)=Sum.inl b := congrArg Sigma.fst h
    cases he
  rw [h0,mul_zero,zero_sub,Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j),
    eval_mul,eval_sub,eval_X,eval_C]
  change -(beta b l i*P.eval (z l i)) = 1*(-(beta b l i*((z l i-x b j)*P.eval (z l i))))*(z l i-x b j)⁻¹
  have hn := sub_ne_zero.mpr (hne l i)
  field_simp
#print axioms normalized_donor_data
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

end

section
/- TwoPlusDonors.lean -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments Polynomial
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6000
variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def jointColumn {J : B → Type} (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (lam : Fin 2 → ℂ) (idx : ∀ b,J b → Fin 5) (b : B) :
    Fin 2 ⊕ J b → Nodes B L → ℂ :=
  Sum.elim
    (fun i => V.mulVec (fun n => (nodes x z n-lam i)⁻¹*chart x z beta n (highNode b 1)))
    (fun j n => V n (highNode b (idx b j))*residue (x b) (idx b j))

/-- The budget is one slot per high group plus one per selected node,
rather than two slots per high group. No choice of the left target
changes the underlying inverse chart. -/
theorem two_plus_donors {J : B → Type} [∀ b,Fintype (J b)]
    (slots : Fintype.card B + (∑ b,Fintype.card (J b)) ≤ Fintype.card L*2)
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (hx : ∀ b,Function.Injective (x b))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (hx0 : ∀ b i,x b i≠0) (hz0 : ∀ l i,z l i≠0) (hxz : ∀ b k l i,x b k≠z l i)
    (lam : Fin 2 → ℂ) (hl : ∀ i,lam i≠0)
    (hxl : ∀ b k i,x b k≠lam i) (hzl : ∀ l j i,z l j≠lam i)
    (idx : ∀ b,J b → Fin 5)
    (hi : ∀ b,Function.Injective (Sum.elim lam (fun j => x b (idx b j)))) :
    ∃ beta : B → L → Fin 2 → ℂ, ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
      V*chart x z beta=1 ∧
      ∀ target : L → ∀ b,Fin 2 ⊕ J b → ℂ,
        ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
          (∀ o i,F o (colIndex lengths 1 i)=0) ∧
          (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
          (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
            (if o=low lengths i then 1 else 0)) ∧
          (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
            (if o=high lengths i then 1 else 0)) ∧
          (∀ l b j,(F.mulVec (jointColumn x z beta V lam idx b j)) ⟨.inr l,0⟩=target l b j) := by
  classical
  let S := fun b => Unit ⊕ J b
  let T := fun b => Fin 2 ⊕ J b
  obtain ⟨e⟩ : Nonempty ((Sigma S) ↪ L × Fin 2) := by
    apply AllocatedInterpolation.allocate_slots
    simpa [S,Fintype.card_prod,Finset.sum_add_distrib] using slots
  obtain ⟨beta,hq,hzq⟩ := exists_allocated_beta x z e hxz
  have hj (l : L) : Function.Injective (z l) := by
    intro i j h
    exact congrArg Prod.snd (hz (show z (l,i).1 (l,i).2=z (l,j).1 (l,j).2 from h))
  obtain ⟨V,hV⟩ := exists_inverse x z beta hx hj hx0 hz0
  let v := jointColumn x z beta V lam idx
  let readNode (b : B) : T b → ℂ := Sum.elim lam (fun j => x b (idx b j))
  let a (b : B) : T b → ℂ := Sum.elim
    (fun i => -(lam i/(Lagrange.nodal Finset.univ (x b)).eval (lam i))) (fun _ => 1)
  have hv (b : B) (j : T b) :
      a b j ≠ 0 ∧ (∀ c,v b j (highNode c 4)=if c=b then a b j else 0) ∧
      (∀ l i, lowValue (v b j) l (z l i)=
        a b j*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i)))*(z l i-readNode b j)⁻¹) := by
    cases j with
    | inl i =>
      exact normalized_pole_data x z beta V hV hx hx0 hz0 (lam i) (hl i)
        (fun c k => hxl c k i) (fun l k => hzl l k i) b
    | inr j =>
      exact ⟨one_ne_zero,(normalized_donor_data x z beta V hV hx hx0 hz0 b (idx b j)
        (fun l i => (hxz b (idx b j) l i).symm)).2⟩
  have hn (b : B) (i : S b) (j : T b) : z (e ⟨b,i⟩).1 (e ⟨b,i⟩).2≠readNode b j := by
    cases j with
    | inl j => exact hzl _ _ j
    | inr j => exact (hxz b (idx b j) _ _).symm
  refine ⟨beta,V,hV,?_⟩
  intro target
  exact joint_prescribed_projection (T:=T) x z beta e hz readNode hi hn
    (fun b => by simp only [T,S,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega)
    hq hzq v a (fun b j => (hv b j).1) (fun b j => (hv b j).2.1)
    (fun b j => (hv b j).2.2) target
#print axioms two_plus_donors
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

end

section
/- Spectral.lean -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments
noncomputable section
set_option maxHeartbeats 1900000
variable {A G B L : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
    [DecidableEq B] [DecidableEq L] [DecidableEq G]

def powerSum (M : Fin 3 → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) : Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i : Fin 3, M i q.1 p.1 * ((H ^ (![0,1,t+2] i) * E) q.2 p.2)

omit [Fintype L] [DecidableEq L] in
theorem intertwine (H S : Matrix B B ℂ) (E : Matrix B L ℂ) (η : B → ℂ)
    (hs : S*H=diagonal η*S) (n : ℕ) (b : B) (l : L) :
    (S*(H^n*E)) b l=η b ^ n*(S*E) b l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.mul_assoc,Matrix.diagonal_mul,
      ih,pow_succ',mul_assoc]

omit [DecidableEq L] in
theorem spectral_rank (M : Fin 3 → G → A → ℂ) (H S T : Matrix B B ℂ)
    (E : Matrix B L ℂ) (η : B → ℂ)
    (hs : S*H=diagonal η*S) (hi : T*S=1) (t : ℕ) :
    (powerSum M H E t).rank ≤ (spectralSum M η (S*E) t).rank := by
  let R : Matrix (G × B) (G × B) ℂ := fun q p => if q.1=p.1 then T q.2 p.2 else 0
  have eq : R * spectralSum M η (S*E) t = powerSum M H E t := by
    ext q p
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · simp only [R,if_true]
      unfold spectralSum powerSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let n : ℕ := ![0,1,t+2] i
      calc
        _ = M i q.1 p.1 * (T*(S*(H^n*E))) q.2 p.2 := by
          rw [Matrix.mul_apply,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [intertwine H S E η hs n]
          dsimp only [n]
          ring
        _ = _ := by rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
    · intro g _ hg
      simp [R,Ne.symm hg]
    · simp
  rw [← eq]
  exact Matrix.rank_mul_le_right _ _

theorem actual_of_shift (M : Fin 3 → G → A → ℂ) (H S T : Matrix B B ℂ)
    (E : Matrix B L ℂ) (η : B → ℂ) (hs : S*H=diagonal η*S) (hi : T*S=1)
    (hη : ∀ b, η b ≠ 0) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i,lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ),
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (powerSum M H E t).rank ≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : Fin 3,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  obtain ⟨β,x,z,V,hx,hn,hp,hV,hr⟩ := three_powers M η hη (S*E) t lam hl hl0 z0 hz0 hz
  exact ⟨β,x,z,V,hx,hn,hp,hV,(spectral_rank M H S T E η hs hi t).trans hr⟩
#print axioms actual_of_shift
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart

end
end

section
/- PowerTransfer -/
/-! The rank of the full three-term map suffices. The interpolation
data need not realize the given shift itself. Preserving one nonzero
minor permits moving the shift onto the open spectral chart. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments Spectral MvPolynomial
noncomputable section
set_option maxHeartbeats 4000000
variable {A G B L : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
    [DecidableEq B] [DecidableEq L] [DecidableEq G]

omit [DecidableEq L] [DecidableEq G] in
theorem perturb_shift (M : Fin 3 → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) :
    ∃ K : Matrix B B ℂ, Good K ∧ (powerSum M H E t).rank ≤ (powerSum M K E t).rank := by
  obtain ⟨a,ha,hn⟩ := spectral_seed B
  let D := diagonal a
  let f : ℂ →+* MvPolynomial Unit ℂ := C
  let U : Matrix B B (MvPolynomial Unit ℂ) :=
    fun i j => f (D i j) + X () * f ((H-D) i j)
  let line := fun z : ℂ => D + z • (H-D)
  let V : Matrix (G × B) (A × L) (MvPolynomial Unit ℂ) := fun q p =>
    ∑ i : Fin 3, f (M i q.1 p.1) * ((U ^ (![0,1,t+2] i) * E.map f) q.2 p.2)
  have he (z : ℂ) : V.map (eval (fun _ => z)) = powerSum M (line z) E t := by
    let g := eval (fun _ : Unit => z)
    have hU : U.map g = line z := by
      ext i j
      rw [Matrix.map_apply]
      simp [g,U,line,f,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have hE : (E.map f).map g = E := by ext i j;simp [f,g]
    have hn' (n : ℕ) : (U^n * E.map f).map g = (line z)^n*E := by
      rw [Matrix.map_mul,Matrix.map_pow,hU,hE]
    ext q p
    change g (∑ i : Fin 3, f (M i q.1 p.1) * ((U ^ (![0,1,t+2] i) * E.map f) q.2 p.2)) = _
    rw [map_sum]
    unfold powerSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,show g (f (M i q.1 p.1)) = M i q.1 p.1 by simp [g,f]]
    exact congrArg (M i q.1 p.1 * ·) (congrFun (congrFun (hn' (![0,1,t+2] i)) q.2) p.2)
  obtain ⟨P,hp,hr⟩ := GenericRankOpen.rank_bound_polynomial V (fun _ => 1)
  obtain ⟨z,hz,hg⟩ := good_on_line a ha hn H P hp
  refine ⟨line z,hg,?_⟩
  have h := hr (fun _ => z) hz
  rw [he 1,he z,show line 1=H by simp [line]] at h
  exact h
#print axioms perturb_shift

theorem actual_for_any_shift (M : Fin 3 → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i,lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ),
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (powerSum M H E t).rank ≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : Fin 3,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  obtain ⟨K,⟨S,T,η,hs,hi,hn⟩,hr⟩ := perturb_shift M H E t
  obtain ⟨β,x,z,V,hx,h0,hp,hV,hr'⟩ := actual_of_shift M K S T E η hs hi hn t lam hl hl0 z0 hz0 hz
  exact ⟨β,x,z,V,hx,h0,hp,hV,hr.trans hr'⟩
#print axioms actual_for_any_shift
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
end

section
/- SeparateDonors -/
/-! Separate every additional label from the common third pole.
The first two poles, all right nodes and all left data remain fixed. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments Spectral Filter PoleFinitePerturbation
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
variable {A G B L J : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
    [DecidableEq B] [DecidableEq L] [DecidableEq G] [Fintype J]

def mergeLeft (M : Fin 2 ⊕ J → G → A → ℂ) : Fin 3 → G → A → ℂ :=
  ![M (.inl 0), M (.inl 1), fun g a => ∑ j : J,M (.inr j) g a]

def kernelEntry (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (w : ℂ) (b : B) (l : L) : ℂ :=
  (projection lengths 0 V *
    diagonal (fun n : Nodes B L => (nodes x z n-w)⁻¹) *
    columns lengths 0 (nodes x z) (weights beta))
      ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩

def selectedSum (M : Fin 2 ⊕ J → G → A → ℂ)
    (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ J → ℂ) :
    Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i, M i q.1 p.1 * kernelEntry beta x z V (u i) q.2 p.2

omit [Fintype A] [Fintype G] [DecidableEq G] in
theorem merged (M : Fin 2 ⊕ J → G → A → ℂ)
    (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (lam : Fin 3 → ℂ) :
    selectedSum M beta x z V (Sum.elim (fun i : Fin 2 => lam i.castSucc) (fun _ => lam 2)) =
    Matrix.of (fun (q : G × B) (p : A × L) =>
      ∑ i : Fin 3,mergeLeft M i q.1 p.1 * kernelEntry beta x z V (lam i) q.2 p.2) := by
  ext q p
  simp [selectedSum,Fintype.sum_sum_type,Fin.sum_univ_succ,
    mergeLeft,Finset.sum_mul,add_assoc]

theorem split_labels (M : Fin 2 ⊕ J → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i,lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      (∀ i : Fin 2,u (.inl i)=lam i.castSucc) ∧
      (powerSum (mergeLeft M) H E t).rank ≤ (selectedSum M beta x z V u).rank := by
  obtain ⟨beta,x,z,V,hx,h0,hp,hV,hr⟩ :=
    actual_for_any_shift (mergeLeft M) H E t lam hl hl0 z0 hz0 hz
  obtain ⟨s,hs,_⟩ := spectral_seed J
  let u := fun a : ℂ => Sum.elim (fun i : Fin 2 => lam i.castSucc)
    (fun j : J => lam 2+a*s j)
  have hu (i : Fin 2 ⊕ J) : Continuous (fun a => u a i) := by
    cases i with
    | inl _ => exact continuous_const
    | inr j => exact continuous_const.add (continuous_id.mul continuous_const)
  have hbase (n : Nodes B L) (i : Fin 2 ⊕ J) : nodes x z n ≠ u 0 i := by
    cases i with
    | inl i => exact hp n i.castSucc
    | inr j => simpa [u] using hp n 2
  have hc : ContinuousAt (fun a => selectedSum M beta x z V (u a)) 0 := by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro p
    unfold selectedSum
    apply tendsto_finsetSum
    intro i _
    apply ContinuousAt.mul continuousAt_const
    have formula (a : ℂ) : kernelEntry beta x z V (u a i) q.2 p.2 =
        ∑ n, projection lengths 0 V ⟨.inr p.2,0⟩ n * (nodes x z n-u a i)⁻¹ *
          columns lengths 0 (nodes x z) (weights beta) n ⟨.inl q.2,(0 : Fin 1)⟩ := by
      rw [kernelEntry,Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    simp only [formula]
    apply tendsto_finsetSum
    intro n _
    exact (continuousAt_const.mul ((continuousAt_const.sub (hu i).continuousAt).inv₀
      (sub_ne_zero.mpr (hbase n i)))).mul continuousAt_const
  have h1 : ∀ᶠ a in 𝓝 (0:ℂ),∀ n i,nodes x z n≠u a i := by
    refine eventually_all.mpr fun n => eventually_all.mpr fun i => ?_
    filter_upwards [(hu i).continuousAt.eventually_ne (hbase n i).symm] with a h using h.symm
  have h2 : ∀ᶠ a in 𝓝 (0:ℂ),∀ i,u a i≠0 := by
    refine eventually_all.mpr fun i => (hu i).continuousAt.eventually_ne ?_
    cases i with
    | inl i => exact hl0 i.castSucc
    | inr j => simpa [u] using hl0 2
  have h3 : ∀ᶠ a in 𝓝 (0:ℂ),∀ i : Fin 2,∀ j : J,u a (.inr j)≠lam i.castSucc := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hu (.inr j)).continuousAt.eventually_ne ?_
    have hn : (2 : Fin 3) ≠ i.castSucc := by fin_cases i <;> decide
    simpa [u] using (hl.ne hn)
  obtain ⟨a,ha,⟨h1',h2',h3'⟩,hr'⟩ :=
    exists_nonzero_rank _ hc (h1.and (h2.and h3))
  refine ⟨beta,x,z,V,u a,hx,h0,hV,?_,h2',h1',fun _ => rfl,?_⟩
  · rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (Fin.castSucc_injective _ (hl hij))
    · exact (h3' i j hij.symm).elim
    · exact (h3' j i hij).elim
    · exact congrArg Sum.inr (hs (mul_left_cancel₀ ha (add_left_cancel hij)))
  · have hu0 : u 0=Sum.elim (fun i : Fin 2 => lam i.castSucc) (fun _ => lam 2) := by
      funext i
      cases i <;> simp [u]
    rw [hu0,merged] at hr'
    exact hr.trans hr'
#print axioms split_labels
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
end

section
/- FillLabels -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Function
noncomputable section
set_option maxHeartbeats 2300000
variable {X I N S : Type} [Fintype X] [Fintype I] [Fintype N] [Fintype S]

/-- Place the prescribed unowned labels and the shared labels without
any accidental coincidence. This gives the exact shared locus. -/
theorem fill_labels (sel : I ↪ X) (r : S ↪ N)
    (cap : Fintype.card I + Fintype.card S ≤ Fintype.card X)
    (right : N → ℂ) (hr : Injective right) (hr0 : ∀ n,right n≠0)
    (u : Fin 2 ⊕ I → ℂ) (hu : Injective u) (hu0 : ∀ i,u i ≠ 0)
    (avoid : ∀ n i,right n ≠ u i) :
    ∃ (w : X → ℂ) (share : S ↪ X),
      Injective w ∧ (∀ x,w x ≠ 0) ∧ (∀ x i,w x ≠ u (.inl i)) ∧
      (∀ i,w (sel i) = u (.inr i)) ∧
      (∀ x n,w x=right n ↔ ∃ s,share s=x ∧ r s=n) := by
  classical
  have size : Fintype.card S ≤ Fintype.card ↥(Set.range sel)ᶜ := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective sel.injective]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le size
  let share : S ↪ X := ⟨fun s => (emb s).1,fun _ _ h => emb.injective (Subtype.ext h)⟩
  have hdis (i : I) (s : S) : sel i ≠ share s :=
    fun h => (emb s).2 ⟨i,h⟩
  let e : I ⊕ S → X := Sum.elim sel share
  have he : Injective e := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (sel.injective h)
    · exact (hdis i j h).elim
    · exact (hdis j i h.symm).elim
    · exact congrArg Sum.inr (share.injective h)
  let v : I ⊕ S → ℂ := Sum.elim (fun i => u (.inr i)) (fun s => right (r s))
  have hv : Injective v := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Sum.inr.inj (hu h))
    · exact (avoid (r j) (.inr i) h.symm).elim
    · exact (avoid (r i) (.inr j) h).elim
    · exact congrArg Sum.inr (r.injective (hr h))
  let bad := ({0} : Set ℂ) ∪ Set.range right ∪ Set.range u
  have hb : bad.Finite := ((Set.finite_singleton _).union
    (Set.finite_range right)).union (Set.finite_range u)
  let avoidAll := hb.infinite_compl.natEmbedding badᶜ
  let new : X → ℂ := fun x => (avoidAll (Fintype.equivFin X x).val).1
  have hn (x : X) : new x ∉ bad := (avoidAll (Fintype.equivFin X x).val).2
  have hi : Injective new := fun _ _ h => (Fintype.equivFin X).injective
    (Fin.ext (avoidAll.injective (Subtype.ext h)))
  have hvb (i : I ⊕ S) : v i ∈ bad := by
    cases i with
    | inl i => exact Or.inr ⟨.inr i,rfl⟩
    | inr s => exact Or.inl (Or.inr ⟨r s,rfl⟩)
  let w := extend e v new
  have loc (x : X) : (∃ i,e i=x ∧ w x=v i) ∨ (w x=new x ∧ x ∉ Set.range e) := by
    by_cases hx : ∃ i,e i=x
    · obtain ⟨i,rfl⟩ := hx
      exact .inl ⟨i,rfl,he.extend_apply _ _ _⟩
    exact .inr ⟨extend_apply' _ _ x hx,hx⟩
  refine ⟨w,share,?_,?_,?_,fun i => he.extend_apply v new (.inl i),?_⟩
  · intro x y eq
    rcases loc x with ⟨i,rfl,hx⟩|⟨hx,_⟩ <;>
      rcases loc y with ⟨j,rfl,hy⟩|⟨hy,_⟩ <;> rw [hx,hy] at eq
    · exact congrArg e (hv eq)
    · exact (hn y (eq ▸ hvb i)).elim
    · exact (hn x (eq.symm ▸ hvb j)).elim
    · exact hi eq
  · intro x
    rcases loc x with ⟨i,_,hx⟩|⟨hx,_⟩ <;> rw [hx]
    · cases i with
      | inl i => exact hu0 (.inr i)
      | inr s => exact hr0 (r s)
    · exact fun h => hn x (Or.inl (Or.inl h))
  · intro x i
    rcases loc x with ⟨j,_,hx⟩|⟨hx,_⟩ <;> rw [hx]
    · cases j with
      | inl j => exact hu.ne (show (Sum.inr j : Fin 2 ⊕ I) ≠ .inl i by simp)
      | inr s => exact avoid _ _
    · exact fun h => hn x (Or.inr ⟨.inl i,h.symm⟩)
  · intro x n
    constructor
    · intro eq
      rcases loc x with ⟨i,h,hx⟩|⟨hx,_⟩ <;> rw [hx] at eq
      · cases i with
        | inl i => exact (avoid n (.inr i) eq.symm).elim
        | inr s => exact ⟨s,h,hr eq⟩
      exact (hn x (Or.inl (Or.inr ⟨n,eq.symm⟩))).elim
    · rintro ⟨s,rfl,rfl⟩
      exact he.extend_apply v new (.inr s)
#print axioms fill_labels
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
end

section
/- PairLabels -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments Function
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {B L N S : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  [Fintype N] [Fintype S]
abbrev Locations (B L : Type) := (B × Fin 5) ⊕ (L × Fin 2)
def xOf (w : Locations B L → ℂ) (b : B) (j : Fin 5) := w (.inl (b,j))
def zOf (w : Locations B L → ℂ) (l : L) (j : Fin 2) := w (.inr (l,j))
variable {J : B → Type} [∀ b,Fintype (J b)]

def CanSet (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (lam : Fin 2 → ℂ) : Prop :=
    ∃ beta : B → L → Fin 2 → ℂ, ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
      V*chart x z beta=1 ∧
      ∀ target : L → ∀ b,Fin 2 ⊕ J b → ℂ,
        ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
          (∀ o i,F o (colIndex lengths 1 i)=0) ∧
          (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
          (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
            (if o=low lengths i then 1 else 0)) ∧
          (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
            (if o=high lengths i then 1 else 0)) ∧
          (∀ l b j,(F.mulVec (jointColumn x z beta V lam idx b j)) ⟨.inr l,0⟩=target l b j)

def Fits (idx : ∀ b,J b → Fin 5) (r : S ↪ N) (right : N → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) : Prop :=
  ∃ (w : Locations B L → ℂ) (share : S ↪ Locations B L),
    Injective w ∧ (∀ x,w x ≠ 0) ∧ (∀ x i,w x ≠ u (.inl i)) ∧
    (∀ b j,xOf w b (idx b j) = u (.inr ⟨b,j⟩)) ∧
    (∀ x n,w x=right n ↔ ∃ s,share s=x ∧ r s=n) ∧
    CanSet idx (xOf w) (zOf w) (fun i => u (.inl i))

theorem fit_left (idx : ∀ b,J b ↪ Fin 5) (r : S ↪ N)
    (slots : Fintype.card B + (∑ b,Fintype.card (J b)) ≤ Fintype.card L*2)
    (cap : (∑ b,Fintype.card (J b)) + Fintype.card S ≤
        Fintype.card B*5 + Fintype.card L*2)
    (right : N → ℂ) (hr : Injective right) (hr0 : ∀ n,right n≠0)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hu : Injective u) (hu0 : ∀ i,u i ≠ 0)
    (avoid : ∀ n i,right n ≠ u i) :
    Fits (L:=L) (fun b => idx b) r right u := by
  let sel : Sigma J ↪ Locations B L :=
    ⟨fun p => .inl (p.1,idx p.1 p.2),by
      rintro ⟨b,i⟩ ⟨c,j⟩ h
      have hb : b=c := congrArg Prod.fst (Sum.inl.inj h)
      subst c
      have he : i=j := (idx b).injective (congrArg Prod.snd (Sum.inl.inj h))
      rw [he]⟩
  have lim : Fintype.card (Sigma J) + Fintype.card S ≤ Fintype.card (Locations B L) := by
    simpa [Locations,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod] using cap
  obtain ⟨w,s,hw,h0,hp,hd,hs⟩ := fill_labels sel r lim right hr hr0 u hu hu0 avoid
  have hd' (b : B) (j : J b) : xOf w b (idx b j) = u (.inr ⟨b,j⟩) := hd ⟨b,j⟩
  refine ⟨w,s,hw,h0,hp,hd',hs,?_⟩
  have hx (b : B) : Injective (xOf w b) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj (hw h))
  have hz : Injective (fun p : L × Fin 2 => zOf w p.1 p.2) := fun _ _ h => Sum.inr.inj (hw h)
  apply two_plus_donors slots _ _ hx hz (fun _ _ => h0 _) (fun _ _ => h0 _)
    (fun _ _ _ _ => hw.ne (by simp)) _ (fun _ => hu0 _) (fun _ _ _ => hp _ _)
    (fun _ _ _ => hp _ _) _
  intro b
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inl.inj (hu h))
  · exact (hp _ _ h.symm).elim
  · exact (hp _ _ h).elim
  · exact congrArg Sum.inr ((idx b).injective (hx b h))
#print axioms fit_left
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
end

section
/- PairedRepair -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
variable {A G B L S : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G] [Fintype S]
    [DecidableEq B] [DecidableEq L] [DecidableEq G] [DecidableEq A]
variable {J : A → Type} [∀ a,Fintype (J a)]

/-- Left data on a common node tuple. A donor at a selected high
node is used in just its own column, independently of other donors. -/
def leftArrays (p : G → ∀ a, Fin 2 ⊕ J a → ℂ) :
    Fin 2 ⊕ Sigma J → G → A → ℂ :=
  Sum.elim (fun i g a => p g a (.inl i))
    (fun q g a => if q.1=a then p g q.1 (.inr q.2) else 0)

theorem paired_repair (idx : ∀ a,J a ↪ Fin 5) (r : S ↪ Nodes B L)
    (slots : Fintype.card A + (∑ a,Fintype.card (J a)) ≤ Fintype.card G*2)
    (cap : (∑ a,Fintype.card (J a)) + Fintype.card S ≤
        Fintype.card A*5 + Fintype.card G*2)
    (p : G → ∀ a,Fin 2 ⊕ J a → ℂ) (H : Matrix B B ℂ) (E : Matrix B L ℂ) (t : ℕ) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ Sigma J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=G) (fun a => idx a) r (nodes x z) u ∧
      (powerSum (mergeLeft (leftArrays p)) H E t).rank ≤
        (selectedSum (leftArrays p) beta x z V u).rank := by
  let lam : Fin 3 → ℂ := fun i => ((i.val+1 : ℕ) : ℂ)
  have hl : Function.Injective lam := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) h))
  have h0 (i : Fin 3) : lam i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hz (i : Fin 3) : (4 : ℂ) ≠ lam i := by fin_cases i <;> norm_num [lam]
  obtain ⟨beta,x,z,V,u,hx,hx0,hV,hu,hu0,ha,_,hr⟩ :=
    split_labels (leftArrays p) H E t lam hl h0 4 (by norm_num) hz
  exact ⟨beta,x,z,V,u,hx,hx0,hV,hu,hu0,ha,
    TriangularLeftChart.fit_left idx r slots cap _ hx hx0 _ hu hu0 ha,hr⟩
#print axioms paired_repair
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
end

section
/- PairedPaths -/
set_option synthInstance.maxHeartbeats 260000

section
/- PathProjection.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil PathDimensions LinearMap Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {l s d t : ℕ}
def zeroOut (Y : Out l s → ℂ) (i j : ℕ) :=
  if hi : i< l then if hj : j≤ s then Y (⟨i,hi⟩,⟨j,by omega⟩) else 0 else 0

def readDiag (l s d : ℕ) : (Out l s → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := projectAt d (zeroOut Y)
  map_add' Y Z := by
    have h i j : zeroOut (Y+Z) i j=zeroOut Y i j+zeroOut Z i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,mul_add,sum_add_distrib]
  map_smul' a Y := by
    have h i j : zeroOut (a • Y) i j=a*zeroOut Y i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intros
    ring

theorem read_kills (hs : s≤ d) (hl : d< l) :
    (readDiag l s d).comp (pair l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro X
  change projectAt d (zeroOut ((pair l s).mulVec X))=0
  calc
    _ = projectAt d (pathImage (pad l s X)) := by
      apply project_at_congr
      intro i j hij
      have hi : i< l := by omega
      unfold zeroOut
      rw [dif_pos hi]
      by_cases hj : j≤ s
      · rw [dif_pos hj,action];rfl
      rw [dif_neg hj,pathImage,if_neg (show j≠0 by omega)]
      rw [pad_supported l s X i j (Or.inr (by omega)),
          pad_supported l s X (i+1) (j-1) (Or.inr (by omega)),zero_add]
    _ = 0 := (project_at_path d (pad l s X)).trans
      (pad_supported l s X 0 d (Or.inr hs))

def gapOne (t : ℕ) : ℂ →ₗ[ℂ] ker (pair t (t+1)).mulVecLin :=
  (toKernel t (t+1)).comp (LinearMap.pi fun _ => LinearMap.id)
theorem endpoint_values (x : ℂ) (j : Fin (t+1)) :
    (gapOne t x).val (Fin.last t,j)=if j.val=0 then (-1:ℂ)^t*x else 0 := by
  change lift t (t+1) (fun _ => x) t j.val = _
  unfold lift paddedParameter
  by_cases h : j.val=0
  · simp [h]
  simp [h]

def deltaBlock (l s t : ℕ) (C V : ℕ → ℂ) :
    (In t (t+1) → ℂ) →ₗ[ℂ] (Out l s → ℂ) where
  toFun X u := endpointRepair t C V (X (Fin.last t,0)) u.1.val u.2.val
  map_add' X Y := by
    funext u
    simp only [Pi.add_apply, endpointRepair]; ring
  map_smul' a X := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,endpointRepair];ring

theorem projected_delta (hl : d< l) (t : ℕ) (C V : ℕ → ℂ)
    (hV : ∀ j, s< j → V j=0) (x : ℂ) :
    readDiag l s d (deltaBlock l s t C V (gapOne t x).val)=anti d C V*x := by
  change projectAt d (zeroOut _) = _
  refine Eq.trans (project_at_congr ?_) (project_endpoint t d C V x)
  intro i j hij
  unfold zeroOut
  rw [dif_pos (show i< l by omega)]
  by_cases hj : j≤ s
  · rw [dif_pos hj]
    change endpointRepair t C V ((gapOne t x).val (Fin.last t,0)) i j = _
    simp [endpoint_values]
  rw [dif_neg hj,endpointRepair,hV j (by omega),mul_zero]

#print axioms read_kills
#print axioms endpoint_values
#print axioms projected_delta
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathEntries.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Physical order is always left endpoint, right terminal column. -/
def sample (l s t d : ℕ) (C V : ℕ → ℂ) (x : ℂ) :=
  readDiag l s d (deltaBlock l s t C V (gapOne t x).val)

theorem sample_sum {ι : Type} [Fintype ι] {l s d : ℕ}
    (hl : d< l) (t : ℕ) (C V : ι → ℕ → ℂ) (hV : ∀ a j, s< j → V a j=0)
    (x : ι → ℂ) :
    readDiag l s d (∑ a, deltaBlock l s t (C a) (V a) (gapOne t (x a)).val)=
      ∑ a, anti d (C a) (V a)*x a := by
  rw [map_sum]
  exact sum_congr rfl fun a _ => projected_delta hl t _ _ (hV a) _

def longSample (low : Bool) (t : ℕ) (a b c z x : ℂ) :=
  if low then sample t (t-1) t (t-1) (lowC t z) (lowV a b c) x
  else sample (t+2) (t+1) t (t+1) (highC a b c) (highV t z) x

def shortSample (low second : Bool) (t : ℕ) (a b c ε x y z u : ℂ) :=
  if low then sample (t+1) (t-1) t (if second then t else t-1)
    (tailV t a b c ε) (lowV x y z) u
  else sample (t+2) t t (if second then t+1 else t) (highC x y z) (tailV t a b c ε) u

def middleSample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :=
  if low then sample (t+1) t t t (tailV t a b c ε) (pulse t z) u
  else sample (t+1) t t t (pulse t z) (tailV t a b c ε) u

theorem low_support (t : ℕ) (ht : 3≤ t) (x y z : ℂ) (j : ℕ) (hj : t-1< j) :
    lowV x y z j=0 := by
  simp [lowV,pulse,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]
theorem tail_support (t : ℕ) (a b c ε : ℂ) (j : ℕ) (hj : t< j) :
    tailV t a b c ε j=0 := by
  simp [tailV,pulse,show j≠t-1 by omega,show j≠t by omega,show j≠0 by omega]

theorem long_sample (low : Bool) (t : ℕ) (ht : 3≤ t) (a b c z x : ℂ) :
    longSample low t a b c z x=longEntry low t a b c z*x := by
  cases low <;> simp only [longSample, Bool.false_eq_true,if_false,if_true,sample,longEntry]
  · apply projected_delta (by omega)
    intro j hj
    simp [highV,pulse,show j≠t-2 by omega,show j≠t-3 by omega,show j≠t by omega]
  · rw [anti_swap]
    exact projected_delta (by omega) t _ _ (low_support t ht a b c) x

theorem short_sample (low second : Bool) (t : ℕ) (ht : 3≤ t) (a b c ε x y z u : ℂ) :
    shortSample low second t a b c ε x y z u=shortEntry low second t a b c ε x y z*u := by
  cases low <;> simp only [shortSample, Bool.false_eq_true,if_false,if_true,sample,shortEntry]
  · exact projected_delta (by split <;> omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    exact projected_delta (by split <;> omega) t _ _ (low_support t ht x y z) u

theorem middle_sample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :
    middleSample low t a b c ε z u=anti t (pulse t z) (tailV t a b c ε)*u := by
  cases low <;> simp only [middleSample, Bool.false_eq_true,if_false,if_true,sample]
  · exact projected_delta (by omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    apply projected_delta (by omega)
    intro j hj
    simp [pulse,show j≠t by omega]

#print axioms sample_sum
#print axioms long_sample
#print axioms short_sample
#print axioms middle_sample
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathCoker.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathDimensions Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

def allDiag (l s : ℕ) : (Out l s → ℂ) →ₗ[ℂ] (Fin (l-s) → ℂ) :=
  LinearMap.pi fun j => readDiag l s (s+j.val)

def firstColumn (l s : ℕ) (z : Fin (l-s) → ℂ) (q : Out l s) :=
  if h : s ≤ q.1.val ∧ q.2.val=0 then
    (-1:ℂ)^q.1.val * z ⟨q.1.val-s,by omega⟩ else 0

theorem diag_right_inverse (l s : ℕ) (z : Fin (l-s) → ℂ) :
    allDiag l s (firstColumn l s z)=z := by
  funext j
  let d := s+j.val
  have hd : d < l := by unfold d; omega
  have hs : s≤d := by unfold d; omega
  change projectAt d (zeroOut (firstColumn l s z))=z j
  unfold projectAt
  rw [sum_eq_single d]
  · rw [Nat.sub_self,zeroOut,dif_pos hd,dif_pos (Nat.zero_le _)]
    have hh : (⟨d-s,by omega⟩ : Fin (l-s))=j := Fin.ext (show d-s=j.val by unfold d;omega)
    simp only [firstColumn,hs, and_self,dif_pos trivial,hh]
    rw [← mul_assoc,← mul_pow];simp
  · intro i hi hn
    have hi' := mem_range.mp hi
    rw [zeroOut,dif_pos (show i < l by omega)]
    by_cases h : d-i ≤ s
    · rw [dif_pos h]
      simp [firstColumn,show d-i≠0 by omega]
    rw [dif_neg h,mul_zero]
  · simp

theorem diag_exact (l s : ℕ) :
    LinearMap.range (pair l s).mulVecLin=ker (allDiag l s) := by
  have ha : Function.Surjective (allDiag l s) := fun z => ⟨_,diag_right_inverse l s z⟩
  have sub : LinearMap.range (pair l s).mulVecLin ≤ ker (allDiag l s) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker]
    funext j
    have h := read_kills (l:=l) (s:=s) (d:=s+j.val) (by omega) (by omega)
    exact DFunLike.congr_fun h x
  apply Submodule.eq_of_le_of_finrank_eq sub
  have h := finrank_range_add_finrank_ker (pair l s).mulVecLin
  have h' := finrank_range_add_finrank_ker (allDiag l s)
  rw [kernel_dimension] at h
  rw [range_eq_top.mpr ha,finrank_top] at h'
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h h'
  rw [Nat.add_mul,one_mul] at h
  rw [Nat.mul_add,mul_one] at h'
  have arithmetic (R K : ℕ) (u : R+(s-l)=l*s+s) (v : l-s+K=l*s+l) : R=K := by omega
  exact arithmetic _ _ h h'

#print axioms diag_right_inverse
#print axioms diag_exact
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- ProjectedArray.lean -/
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

end

section
/- PathSizes.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000
variable {V W V' W' : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

def replicateMap (ι : Type) (A : V →ₗ[ℂ] W) : (ι → V) →ₗ[ℂ] (ι → W) :=
  LinearMap.pi fun i => A.comp (LinearMap.proj i)

def kerRep (ι : Type) (A : V →ₗ[ℂ] W) : ker (replicateMap ι A) ≃ₗ[ℂ] (ι → ker A) where
  toFun x i := ⟨x.val i,mem_ker.mpr (congrFun (mem_ker.mp x.property) i)⟩
  invFun z := ⟨fun i => (z i).val,mem_ker.mpr (funext fun i => mem_ker.mp (z i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kerPair (A : V →ₗ[ℂ] W) (B : V' →ₗ[ℂ] W') :
    ker (A.prodMap B) ≃ₗ[ℂ] (ker A × ker B) where
  toFun x := (⟨x.val.1,mem_ker.mpr (congrArg Prod.fst (mem_ker.mp x.property))⟩,
    ⟨x.val.2,mem_ker.mpr (congrArg Prod.snd (mem_ker.mp x.property))⟩)
  invFun z := ⟨(z.1.val,z.2.val),mem_ker.mpr
    (Prod.ext (mem_ker.mp z.1.property) (mem_ker.mp z.2.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Counts (A : V →ₗ[ℂ] W) (k c : ℕ) :=
  finrank ℂ (ker A)=k ∧ finrank ℂ W+k=finrank ℂ V+c

theorem pair_counts (l s : ℕ) : Counts (pair l s).mulVecLin (s-l) (l-s) := by
  refine ⟨kernel_dimension l s,?_⟩
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul]
  omega

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
variable {A : V →ₗ[ℂ] W} {B : V' →ₗ[ℂ] W'} {k c k' c' : ℕ}

theorem Counts.join (ha : Counts A k c) (hb : Counts B k' c') :
    Counts (A.prodMap B) (k+k') (c+c') := by
  rcases ha with ⟨h,h'⟩
  rcases hb with ⟨g,g'⟩
  constructor
  · rw [(kerPair A B).finrank_eq,finrank_prod,h,g]
  · rw [finrank_prod,finrank_prod];omega

theorem Counts.many (ha : Counts A k c) (ι : Type) [Fintype ι] :
    Counts (replicateMap ι A) (Fintype.card ι*k) (Fintype.card ι*c) := by
  constructor
  · rw [(kerRep ι A).finrank_eq,finrank_pi_fintype,ha.1];simp
  · simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [← Nat.mul_add,← Nat.mul_add,ha.2]

omit [FiniteDimensional ℂ W] in
theorem Counts.ranks (ha : Counts A k c) :
    finrank ℂ (ker A)=k ∧ finrank ℂ W-finrank ℂ (LinearMap.range A)=c := by
  have h := finrank_range_add_finrank_ker A
  rcases ha with ⟨h1,h2⟩
  exact ⟨h1,by omega⟩

#print axioms pair_counts
#print axioms Counts.join
#print axioms Counts.many
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathFamily.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2400000

def longS (low : Bool) (t : ℕ) := if low then t-1 else t+1
def shortS (low : Bool) (t : ℕ) := if low then t-1 else t
def donor (n h k t : ℕ) :=
  (replicateMap (Fin n × Fin h) (pair t (t+1)).mulVecLin).prodMap
    (replicateMap (Fin n × Fin k) (pair t (t+1)).mulVecLin)
def receivers (n h w d a b t : ℕ) :=
  ((replicateMap (Fin w × Fin h) (pair (a+2) a).mulVecLin).prodMap
    (replicateMap (Fin n × Fin h) (pair (b+1) b).mulVecLin)).prodMap
    (replicateMap (Fin d) (pair (t+1) t).mulVecLin)
/-- The two balanced subfamilies have different lengths in LOW. -/
def balanced (low : Bool) (n h k w e t : ℕ) :=
  let u := if low then t else t+1
  let v := if low then t+1 else t
  (replicateMap (Fin n × Fin e) (pair u u).mulVecLin).prodMap
    (replicateMap (Fin w × Fin (h+k)) (pair v v).mulVecLin)

def family (low : Bool) (n h k w e t : ℕ) :=
  ((donor n h k t).prodMap
    (receivers n h w (e*w) (shortS low t) (longS low t) t)).prodMap
    (balanced low n h k w e t)

theorem donor_counts (n h k t : ℕ) :
    Counts (donor n h k t) ((h+k)*n) 0 := by
  have x : Counts (pair t (t+1)).mulVecLin 1 0 := by
    simpa using pair_counts t (t+1)
  have z := (x.many (Fin n × Fin h)).join (x.many (Fin n × Fin k))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show (h+k)*n=n*h+n*k by ring]
  exact z

theorem receiver_counts (n h w d a b t : ℕ) :
    Counts (receivers n h w d a b t) 0 (h*n+2*h*w+d) := by
  have one (s : ℕ) : Counts (pair (s+1) s).mulVecLin 0 1 := by
    simpa using pair_counts (s+1) s
  have two : Counts (pair (a+2) a).mulVecLin 0 2 := by
    simpa using pair_counts (a+2) a
  have z := ((two.many (Fin w × Fin h)).join ((one b).many (Fin n × Fin h))).join
    ((one t).many (Fin d))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show h*n+2*h*w+d=w*h*2+n*h+d by ring]
  exact z

theorem balanced_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (balanced low n h k w e t) 0 0 := by
  have sq (s : ℕ) : Counts (pair s s).mulVecLin 0 0 := by simpa using pair_counts s s
  have z := ((sq (if low then t else t+1)).many (Fin n × Fin e)).join
    ((sq (if low then t+1 else t)).many (Fin w × Fin (h+k)))
  simp only [mul_zero,add_zero] at z
  exact z

theorem family_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (family low n h k w e t) ((h+k)*n) (h*n+2*h*w+e*w) := by
  have z := ((donor_counts n h k t).join
    (receiver_counts n h w (e*w) (shortS low t) (longS low t) t)).join
      (balanced_counts low n h k w e t)
  simp only [zero_add,add_zero] at z
  exact z
#print axioms family_counts
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathMaps.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

abbrev domOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := V
abbrev codOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := W
def spread (t : ℕ) := (ker (pair t (t+1)).mulVecLin).subtype.comp (gapOne t)
def put (low : Bool) (n h k w e t : ℕ) :
    Source n h k →ₗ[ℂ] domOf (family low n h k w e t) :=
  (((replicateMap (Fin n × Fin h) (spread t)).prodMap
    (replicateMap (Fin n × Fin k) (spread t))).prod 0).prod 0
theorem put_ker (low : Bool) (n h k w e t : ℕ) (x : Source n h k) :
    put low n h k w e t x ∈ ker (family low n h k w e t) := by
  rw [mem_ker]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact funext fun i => mem_ker.mp (gapOne t (x.1 i)).property
  · exact funext fun i => mem_ker.mp (gapOne t (x.2 i)).property
  · exact map_zero (receivers n h w (e*w) (shortS low t) (longS low t) t)
  · exact map_zero (balanced low n h k w e t)

def shortId {w : ℕ} (r : Fin (2*w)) : Fin w := ⟨(firstId r).val,first_small r⟩
def shortD (a : ℕ) (second : Bool) := if second then a+1 else a

def collect (n h w d a b t : ℕ) :
    codOf (receivers n h w d a b t) →ₗ[ℂ] Rows n h w d :=
  let sh : ((Fin w × Fin h) → Out (a+2) a → ℂ) →ₗ[ℂ] Table (2*w) h :=
    LinearMap.pi fun rj => (readDiag (a+2) a (shortD a (isSecond rj.1))).comp
      (LinearMap.proj (shortId rj.1,rj.2))
  (sh.prodMap (replicateMap (Fin n × Fin h) (readDiag (b+1) b b))).prodMap
    (replicateMap (Fin d) (readDiag (t+1) t t))

theorem collect_zero (n h w d a b t : ℕ) (X : domOf (receivers n h w d a b t)) :
    collect n h w d a b t (receivers n h w d a b t X) = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    have h' := read_kills (l:=a+2) (s:=a) (d:=shortD a (isSecond rj.1))
      (by unfold shortD; split <;> omega) (by unfold shortD;split <;> omega)
    exact DFunLike.congr_fun h' (X.1.1 (shortId rj.1,rj.2))
  · funext ij
    exact DFunLike.congr_fun (read_kills (l:=b+1) (s:=b) (d:=b) le_rfl (by omega)) (X.1.2 ij)
  · funext r
    exact DFunLike.congr_fun (read_kills (l:=t+1) (s:=t) (d:=t) le_rfl (by omega)) (X.2 r)

def project (low : Bool) (n h k w e t : ℕ) :
    codOf (family low n h k w e t) →ₗ[ℂ] Rows n h w (e*w) :=
  (collect n h w (e*w) (shortS low t) (longS low t) t).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _))

theorem project_zero (low : Bool) (n h k w e t : ℕ) :
    (project low n h k w e t).comp (family low n h k w e t) = 0 := by
  apply LinearMap.ext
  intro X
  exact collect_zero n h w (e*w) (shortS low t) (longS low t) t X.1.2

#print axioms put_ker
#print axioms project_zero
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathOutputs.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n N F H k w d : ℕ}

def rawLong (low : Bool) (t : ℕ) (a b c z : ℂ) :=
  deltaBlock (longS low t + 1) (longS low t) t
    (if low then lowC t z else highC a b c) (if low then lowV a b c else highV t z)
    (gapOne t 1).val

def rawShort (low : Bool) (t : ℕ) (a b c ε x y z : ℂ) :=
  deltaBlock (shortS low t + 2) (shortS low t) t
    (if low then tailV t a b c ε else highC x y z)
    (if low then lowV x y z else tailV t a b c ε) (gapOne t 1).val

def rawMiddle (low : Bool) (t : ℕ) (a b c ε z : ℂ) :=
  deltaBlock (t+1) t t (if low then tailV t a b c ε else pulse t z)
    (if low then pulse t z else tailV t a b c ε) (gapOne t 1).val

theorem long_read (low : Bool) (t : ℕ) (ht : 3≤t) (a b c z : ℂ) :
    readDiag _ _ (longS low t) (rawLong low t a b c z) = longSample low t a b c z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem short_read (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    readDiag _ _ (shortD (shortS low t) second) (rawShort low t a b c ε x y z) =
      shortSample low second t a b c ε x y z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem middle_read (low : Bool) (t : ℕ) (a b c ε z : ℂ) :
    readDiag _ _ t (rawMiddle low t a b c ε z) = middleSample low t a b c ε z 1 := by
  cases low <;> rfl

def leftId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val,by omega⟩
def rightId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val+w,by omega⟩
theorem left_short (r : Fin (2*w)) : leftId (shortId r)=firstId r := rfl
theorem right_short (r : Fin (2*w)) : rightId (shortId r)=secondId r := rfl

def rawOutputs (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    codOf (receivers n (H+1) w d (shortS low t) (longS low t) t) :=
  ((fun rj => ∑ i, rawShort low t (M (leftId rj.1) i) (M (rightId rj.1) i)
      (if h : rj.1.val < d then D ⟨rj.1.val,h⟩ i else 0) ε
      (coeff₀ p E x i rj.2) (coeff₁ p E (atRow x.1 i) rj.2) (x.1 (i,rj.2)),
    fun ij => rawLong low t (coeff₀ p E x ij.1 ij.2)
      (coeff₁ p E (atRow x.1 ij.1) ij.2) (x.1 ij) (p.l ij.1)),
    fun r => ∑ i, rawMiddle low t
      (if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)
      (D r i) ε (x.1 (i,Fin.last H)))

theorem raw_read (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    collect n (H+1) w d (shortS low t) (longS low t) t (rawOutputs low t p E M D ε x)=
      physical low t p E M D ε x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    change readDiag _ _ (shortD (shortS low t) (isSecond rj.1))
      ((rawOutputs low t p E M D ε x).1.1 (shortId rj.1,rj.2)) = _
    simp only [rawOutputs,map_sum,short_read low _ t ht,physical,left_short,right_short]
    rfl
  · funext ij
    exact long_read low t ht _ _ _ _
  · funext r
    change readDiag _ _ t ((rawOutputs low t p E M D ε x).2 r) = _
    simp only [rawOutputs,map_sum,middle_read,physical]
#print axioms raw_read
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathLift.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
variable {n h k w e t : ℕ} {low : Bool}

abbrev Domain (low : Bool) (n h k w e t : ℕ) := domOf (family low n h k w e t)
abbrev Target (low : Bool) (n h k w e t : ℕ) := codOf (family low n h k w e t)

def endpoint (t : ℕ) : (CanonicalMatrix.In t (t+1) → ℂ) →ₗ[ℂ] ℂ :=
  ((-1:ℂ)^t) • LinearMap.proj (Fin.last t,0)
theorem endpoint_spread (t : ℕ) (x : ℂ) : endpoint t (spread t x)=x := by
  change (-1:ℂ)^t*(gapOne t x).val (Fin.last t,0)=x
  rw [endpoint_values]
  simp only [Fin.val_zero,if_true,← mul_assoc,← mul_pow]
  simp

def extract (low : Bool) (n h k w e t : ℕ) : Domain low n h k w e t →ₗ[ℂ] Source n h k :=
  ((replicateMap (Fin n × Fin h) (endpoint t)).prodMap
    (replicateMap (Fin n × Fin k) (endpoint t))).comp
    ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _))
theorem extract_put (x : Source n h k) :
    extract low n h k w e t (put low n h k w e t x)=x := by
  exact Prod.ext (funext fun i => endpoint_spread t (x.1 i))
    (funext fun i => endpoint_spread t (x.2 i))

theorem full_pencil
    (B : Domain low n h k w e t →ₗ[ℂ] Target low n h k w e t)
    (R : Source n h k →ₗ[ℂ] Rows n h w (e*w))
    (hB : ∀ x, project low n h k w e t (B (put low n h k w e t x))=R x)
    (hr : finrank ℂ (range R)=min ((h+k)*n) (h*n+2*h*w+e*w))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      finrank ℂ (range (family low n h k w e t + θ • B)) =
        min (finrank ℂ (Domain low n h k w e t)) (finrank ℂ (Target low n h k w e t)) := by
  let u := (put low n h k w e t).codRestrict _ (put_ker low n h k w e t)
  have hc := (family_counts low n h k w e t).ranks
  apply projected_transfer _ B _ (project_zero low n h k w e t) R u LinearMap.id _ _ bad hb
  · exact LinearMap.ext fun x => (hB x).symm
  · rw [hc.1,hc.2]
    exact hr

#print axioms extract_put
#print axioms full_pencil
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathConstruction.lean -/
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

end

section
/- Terminal.lean -/
/-! §5. A single endomorphism implements all prescribed terminal
columns, regardless of the unequal lengths of the paths. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}
abbrev Positions (s : I → ℕ) := (i : I) → Fin (s i+1) → ℂ

def along (s : I → ℕ) (i : I) (k : ℕ) : Positions s :=
  fun j v => if i=j ∧ k=v.val then 1 else 0

def terminalShift (v : I → Positions s) : Module.End ℂ (Positions s) where
  toFun x j u :=
    (if u.val=0 then 0 else x j ⟨u.val-1,by omega⟩) +
      ∑ i, x i (Fin.last (s i)) * v i j u
  map_add' x y := by
    funext j u
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    split <;> ring
  map_smul' a x := by
    funext j u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum, mul_assoc]
    split <;> ring

theorem step_along (v : I → Positions s) (i : I) (k : ℕ) (hk : k < s i) :
    terminalShift v (along s i k)=along s i (k+1) := by
  funext j u
  have h (a : I) : along s i k a (Fin.last (s a))=0 := by
    unfold along
    exact if_neg (by rintro ⟨rfl,h⟩;simp at h;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,zero_mul,sum_const_zero,add_zero]
  unfold along
  split_ifs <;> first | rfl | (exfalso; grind)

theorem terminal_along (v : I → Positions s) (i : I) :
    terminalShift v (along s i (s i))=v i := by
  funext j u
  have h (a : I) : along s i (s i) a (Fin.last (s a))=if i=a then 1 else 0 := by
    by_cases ha : i=a
    · subst a;simp [along]
    simp [along,ha]
  have h' : along s i (s i) j ⟨u.val-1,by omega⟩=0 ∨ u.val=0 := by
    by_cases hu : u.val=0
    · exact Or.inr hu
    left
    unfold along
    exact if_neg (by rintro ⟨rfl,hj⟩;simp at hj;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rcases h' with h'|h' <;> simp [h']

theorem prescribe (v : I → Positions s) (i : I) :
    (terminalShift v ^ (s i+1)) (along s i 0) = v i := by
  have hp (k : ℕ) (hk : k≤ s i) :
      (terminalShift v ^ k) (along s i 0)=along s i k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih (by omega),step_along v i k (by omega)]
  rw [pow_succ',Module.End.mul_apply,hp _ le_rfl,terminal_along]

theorem donor_terminal (v : I → Positions s) (t : ℕ) (i : I) (hs : s i=t+1) :
    (terminalShift v ^ (t+2)) (along s i 0)=v i := by
  rw [show t+2=s i+1 by omega,prescribe]
#print axioms step_along
#print axioms donor_terminal
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathAgreement.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {ι : Type} {n N F H k w e t : ℕ} {low : Bool}

/-- An extra term that factors through the old pencil on either side
does not change the derivative from its kernel to its cokernel. -/
theorem invisible (A : Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t)
    (L : Module.End ℂ (Target low n (H+1) k w e t))
    (U : Module.End ℂ (Domain low n (H+1) k w e t)) (x : Source n (H+1) k) :
    let J := family low n (H+1) k w e t
    let P := project low n (H+1) k w e t
    let y := put low n (H+1) k w e t x
    P ((A + L.comp J + J.comp U) y) = P (A y) := by
  have h := mem_ker.mp (put_ker low n (H+1) k w e t x)
  have z := DFunLike.congr_fun (project_zero low n (H+1) k w e t)
    (U (put low n (H+1) k w e t x))
  simp only [LinearMap.comp_apply,LinearMap.zero_apply] at z
  simp only [LinearMap.add_apply, LinearMap.comp_apply,h,map_zero,add_zero,map_add,z]

/-- For the application to actual factors only the values on a basis
of the donor space need to agree after projection. -/
theorem lift_on_basis (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k))
    (B : Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t)
    (hc : ∀ i, project low n (H+1) k w e t (B (put low n (H+1) k w e t (b i))) =
        project low n (H+1) k w e t (outputs low t e p E M D ε (b i)))
    (hr : finrank ℂ (range (arrayMap low t p E M D ε)) =
      min ((H+1+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      finrank ℂ (range (family low n (H+1) k w e t + θ • B)) =
        min (finrank ℂ (Domain low n (H+1) k w e t)) (finrank ℂ (Target low n (H+1) k w e t)) := by
  have eq : (project low n (H+1) k w e t).comp (B.comp (put low n (H+1) k w e t)) =
      arrayMap low t p E M D ε := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hc]
    exact (raw_read low t ht p E M D ε (b i)).trans (physical_eq low t ht p E he M D ε (b i))
  exact full_pencil B _ (fun x => DFunLike.congr_fun eq x) hr bad hb
#print axioms invisible
#print axioms lift_on_basis
end
end ResearchVerification.Friedland.RectH2.Chain

end
end

section
/- MatrixShift -/
/-! The shift used for the three right moments, in the very same basis
as the pair pencil. The last column is free separately on every path. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks
noncomputable section
set_option maxHeartbeats 3000000
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}

def matShift (v : I → Positions s) : Matrix (Output s) (Output s) ℂ :=
  fun p q => terminalShift v (along s q.1 q.2.val) p.1 p.2

omit [Fintype I] in
theorem along_eq (q p : Output s) :
    along s q.1 q.2.val p.1 p.2 = if p=q then 1 else 0 := by
  have iff : (q.1=p.1 ∧ q.2.val=p.2.val) ↔ p=q := by
    rcases q with ⟨i,u⟩
    rcases p with ⟨j,w⟩
    constructor
    · rintro ⟨rfl,h⟩
      rw [show u=w from Fin.ext h]
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
  exact if_congr iff rfl rfl

theorem shift_selector (v : I → Positions s) :
    matShift v*selector (low s) = selector (high s) := by
  ext p q
  rw [right_select,matShift]
  change terminalShift v (along s q.1 q.2.val) p.1 p.2 = _
  rw [step_along v q.1 q.2.val q.2.isLt]
  exact along_eq (high s q) p

def start (s : I → ℕ) (i : I) : Output s := ⟨i,0⟩

theorem early_columns (v : I → Positions s) (i : I) (k : ℕ) (hk : k ≤ s i)
    (p : Output s) :
    (matShift v ^ k) p (start s i) = along s i k p.1 p.2 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    exact (along_eq (start s i) p).symm
  | succ k ih =>
    let q : Output s := ⟨i,⟨k,by omega⟩⟩
    have eq (j : Output s) : (matShift v ^ k) j (start s i) = if j=q then 1 else 0 :=
      (ih (by omega) j).trans (along_eq q j)
    rw [pow_succ',Matrix.mul_apply]
    simp only [eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change terminalShift v (along s i k) p.1 p.2 = _
    rw [step_along _ _ _ hk]

theorem matrix_terminal (v : I → Positions s) (t : ℕ) (i : I) (hs : s i=t+1)
    (p : Output s) :
    (matShift v ^ (t+2)*selector (low s)) p ⟨i,⟨0,by omega⟩⟩=v i p.1 p.2 := by
  let q : Output s := ⟨i,Fin.last (s i)⟩
  have eq (j : Output s) : (matShift v ^ (s i)) j (start s i) = if j=q then 1 else 0 :=
    (early_columns v i (s i) le_rfl j).trans (along_eq q j)
  rw [right_select,show t+2=s i+1 by omega,pow_succ',Matrix.mul_apply]
  change (∑ j,matShift v p j * (matShift v ^ (s i)) j (start s i))=_
  simp only [eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change terminalShift v (along s i (s i)) p.1 p.2 = _
  rw [terminal_along]
#print axioms shift_selector
#print axioms matrix_terminal
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- ActualPaths -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype S] {s : I → ℕ} {l : K → ℕ}

/-- Whole two-term matrix, including the zeros between distinct path pairs. -/
def pathBase (l : K → ℕ) (s : I → ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => selector (low l) p.1 q.1 * selector (low s) q.2 p.2 +
    selector (high l) p.1 q.1 * selector (high s) q.2 p.2

omit [Fintype I] [Fintype K] in
theorem block_entry (l : K → ℕ) (s : I → ℕ) (k : K) (i : I)
    (q : CanonicalMatrix.Out (l k) (s i)) (p : CanonicalMatrix.In (l k) (s i)) :
    pathBase l s (⟨k,q.1⟩,⟨i,q.2⟩) (⟨k,p.1⟩,⟨i,p.2⟩) =
      CanonicalMatrix.pair (l k) (s i) q p := by
  simp [pathBase,selector,low,high,CanonicalMatrix.pair,Fin.ext_iff]
  split_ifs <;> first | ring1 | (exfalso;omega)

variable {J : Output l → Type} [∀ a,Fintype (J a)]

def leftData (d : Input l → ∀ a,J a → ℂ) (g : Input l) (a : Output l) :
    Fin 2 ⊕ J a → ℂ :=
  Sum.elim (fun i => ![selector (low l) a g,selector (high l) a g] i) (d g a)

def endData (d : Input l → ∀ a,J a → ℂ) (g : Input l) (a : Output l) :=
  ∑ j : Sigma J, if j.1=a then d g j.1 j.2 else 0

def pathExtra (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => endData d q.1 p.1 * (matShift v ^ (t+2) * selector (low s)) q.2 p.2

theorem entry_terminal (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ)
    (i : I) (hs : s i=t+1) (g : Input l) (a : Output l) (b : Output s) :
    pathExtra d v t (g,b) (a,⟨i,⟨0,by omega⟩⟩) = endData d g a*v i b.1 b.2 := by
  unfold pathExtra
  rw [matrix_terminal _ _ _ hs]

theorem three_term (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    powerSum (mergeLeft (leftArrays (leftData d))) (matShift v) (selector (low s)) t =
      pathBase l s + pathExtra d v t := by
  ext q p
  rw [powerSum,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.add_apply]
  change _ * ((matShift v ^ (0:ℕ) * selector (low s)) q.2 p.2) +
    (_ * ((matShift v ^ (1:ℕ) * selector (low s)) q.2 p.2) +
     _ * ((matShift v ^ (t+2) * selector (low s)) q.2 p.2)) = _
  rw [pow_zero,Matrix.one_mul,pow_one,shift_selector,← add_assoc]
  rfl

/-- Both charts use one node tuple. The input lower bound concerns the complete
perturbed pencil, not either of its first two terms separately. -/
theorem path_realization (idx : ∀ a,J a ↪ Fin 5)
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + (∑ a,Fintype.card (J a)) ≤ Fintype.card (Input l)*2)
    (cap : (∑ a,Fintype.card (J a)) + Fintype.card S ≤
        Fintype.card (Output l)*5 + Fintype.card (Input l)*2)
    (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (V : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => idx a) r (nodes x z) u ∧
      (pathBase l s + pathExtra d v t).rank ≤
        (selectedSum (leftArrays (leftData d)) beta x z V u).rank := by
  have h := paired_repair idx r slots cap (leftData d) (matShift v) (selector (low s)) t
  rw [three_term] at h
  exact h
#print axioms block_entry
#print axioms entry_terminal
#print axioms path_realization
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- ChosenEndpoints -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype S] {s : I → ℕ} {l : K → ℕ}

abbrev OneAt {A : Type} [DecidableEq A] (U : Finset A) (a : A) := {_j : Unit // a ∈ U}

def chosen {A : Type} [DecidableEq A] (U : Finset A) (a : A) : OneAt U a ↪ Fin 5 :=
  ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem one_count {A : Type} [Fintype A] [DecidableEq A] (U : Finset A) :
    (∑ a,Fintype.card (OneAt U a))=U.card := by
  have h (a : A) : Fintype.card (OneAt U a) = if a ∈ U then 1 else 0 := by
    by_cases ha : a ∈ U
    · rw [if_pos ha]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(),ha⟩,fun _ => Subsingleton.elim _ _⟩
    · rw [if_neg ha]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun j => ha j.2⟩
  simp [h]

def assign (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (θ : ℂ) (g : Input l) (a : Output l) (_ : OneAt U a) := θ*C g a

theorem end_assignment (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (hC : ∀ g a,a ∉ U → C g a = 0) (θ : ℂ) (g : Input l) (a : Output l) :
    endData (assign U C θ) g a = θ*C g a := by
  unfold endData
  by_cases ha : a ∈ U
  · let j : Sigma (OneAt U) := ⟨a,⟨(),ha⟩⟩
    rw [Finset.sum_eq_single j]
    · simp [j,assign]
    · rintro ⟨b,i⟩ _ hne
      have h : b ≠ a := by
        intro h
        subst b
        exact hne (congrArg (fun i : OneAt U a => Sigma.mk a i) (Subsingleton.elim _ _))
      exact if_neg h
    · simp
  · rw [hC g a ha,mul_zero]
    exact Finset.sum_eq_zero fun j _ => if_neg (show j.1 ≠ a from fun e => ha (by rw [← e]; exact j.2.2))

def endpointCorrection (C : Matrix (Input l) (Output l) ℂ) (v : I → Positions s) (t : ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => C q.1 p.1*(matShift v ^ (t+2)*selector (low s)) q.2 p.2

theorem actual_endpoints (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (hC : ∀ g a,a ∉ U → C g a = 0) (θ : ℂ) (v : I → Positions s) (t : ℕ)
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + U.card ≤ Fintype.card (Input l)*2)
    (cap : U.card + Fintype.card S ≤ Fintype.card (Output l)*5 + Fintype.card (Input l)*2) :
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (V : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (pathBase l s + θ • endpointCorrection C v t).rank ≤
        (selectedSum (leftArrays (leftData (assign U C θ))) beta x z V u).rank := by
  rw [← one_count U] at slots cap
  have h := path_realization (chosen U) r slots cap (assign U C θ) v t
  have eq : pathExtra (assign U C θ) v t=θ • endpointCorrection C v t := by
    ext q p
    simp only [pathExtra,end_assignment U C hC,Matrix.smul_apply,smul_eq_mul,endpointCorrection,mul_assoc]
  rw [eq] at h
  exact h
#print axioms actual_endpoints
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- EndpointAction -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments CanonicalMatrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ}

def endpointSet (l : K → ℕ) (t : ℕ) : Finset (Output l) :=
  (Finset.univ.filter (fun a => l a=t)).image (fun a => ⟨a,Fin.last (l a)⟩)

def signedColumns (l : K → ℕ) (t : ℕ) (C : K → K → ℕ → ℂ) :
    Matrix (Input l) (Output l) ℂ :=
  fun g a => if l a.1=t ∧ a.2.val=t then
    (-1:ℂ)^(g.2.val+t)*C a.1 g.1 g.2.val else 0

theorem signed_supported (l : K → ℕ) (t : ℕ) (C : K → K → ℕ → ℂ)
    (g : Input l) (a : Output l) (ha : a ∉ endpointSet l t) :
    signedColumns l t C g a=0 := by
  rcases a with ⟨a,j⟩
  apply if_neg
  rintro ⟨h,hj⟩
  apply ha
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
  have eq : Fin.last (l a)=j := Fin.ext (h.trans hj.symm)
  rw [eq]

theorem endpoint_count (l : K → ℕ) (t : ℕ) :
    (endpointSet l t).card ≤ Fintype.card K :=
  Finset.card_image_le.trans (Finset.card_le_univ _)

omit [Fintype K] [DecidableEq K] in
/-- The restriction of the actual extra term to any donor and any output
block agrees on the donor kernel with the abstract deltaBlock used in §4. -/
theorem donor_action (t : ℕ) (a : K) (i : I) (ha : l a=t) (hi : s i=t+1)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (b : K) (j : I) (x : ℂ)
    (q : Out (l b) (s j)) :
    let v : I → Positions s := fun m n r => V m n r.val
    let p : In t (t+1) → Output l × Input s := fun u =>
      (⟨a,⟨u.1.val,by omega⟩⟩,⟨i,⟨u.2.val,by omega⟩⟩)
    let out : Input l × Output s := (⟨b,q.1⟩,⟨j,q.2⟩)
    (∑ u : In t (t+1), endpointCorrection (signedColumns l t C) v t out (p u) *
        (gapOne t x).val u) =
      deltaBlock (l b) (s j) t (C a b) (V i j) (gapOne t x).val q := by
  intro v p out
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (Fin.last t)]
  · rw [Finset.sum_eq_single (0 : Fin (t+1))]
    · change (((if l a=t ∧ t=t then (-1:ℂ)^(q.1.val+t)*C a b q.1.val else 0) *
        (matShift v ^ (t+2) * ActualPathBlocks.selector (low s))
          ⟨j,q.2⟩ ⟨i,⟨0,by omega⟩⟩) * (gapOne t x).val (Fin.last t,0)) =
        endpointRepair t (C a b) (V i j) ((gapOne t x).val (Fin.last t,0)) q.1.val q.2.val
      rw [if_pos ⟨ha,rfl⟩,matrix_terminal v t i hi]
      dsimp only [v,endpointRepair]
      ring
    · intro y _ hy
      rw [endpoint_values,if_neg (show y.val≠0 from fun h => hy (Fin.ext h)),mul_zero]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    have h : y.val≠t := fun h => hy (Fin.ext h)
    simp [endpointCorrection,signedColumns,p,h]
  · simp
#print axioms signed_supported
#print axioms donor_action
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- BlockKernel -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks CanonicalMatrix Module LinearMap
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ}

def inBlock (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) :
    (Output l × Input s → ℂ) →ₗ[ℂ] (In (l k) (s i) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun p => (⟨k,p.1⟩,⟨i,p.2⟩))

def outBlock (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) :
    (Input l × Output s → ℂ) →ₗ[ℂ] (Out (l k) (s i) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun p => (⟨k,p.1⟩,⟨i,p.2⟩))

def asMatrix (l : K → ℕ) (s : I → ℕ) :
    (Output l × Input s → ℂ) ≃ₗ[ℂ] Matrix (Input s) (Output l) ℂ where
  toFun x := fun i j => x (j,i)
  invFun X := fun p => X p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem to_paired (l : K → ℕ) (s : I → ℕ) (x : Output l × Input s → ℂ)
    (u : Input l) (v : Output s) :
    (pathBase l s).mulVec x (u,v) = paired s l (asMatrix l s x) v u := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pathBase,paired,Matrix.add_apply,
    Matrix.mul_apply,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·) <;>
    apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro b _ <;>
    change _ = (_ * x (a,b))*_ <;> ring

theorem base_eval (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) (x : Output l × Input s → ℂ) :
    outBlock l s k i ((pathBase l s).mulVec x) =
    (pair (l k) (s i)).mulVec (inBlock l s k i x) := by
  funext q
  exact (to_paired l s x ⟨k,q.1⟩ ⟨i,q.2⟩).trans (block_action s l (asMatrix l s x) i k q.2 q.1)

theorem zero_iff (l : K → ℕ) (s : I → ℕ) (x : Output l × Input s → ℂ) :
    x ∈ ker (pathBase l s).mulVecLin ↔ asMatrix l s x ∈ ker (GroupedPathKernel.pairedLin s l) := by
  rw [mem_ker,mem_ker]
  constructor
  · intro h
    apply Matrix.ext
    intro v u
    exact (to_paired l s x u v).symm.trans (congrFun h (u,v))
  · intro h
    funext p
    exact (to_paired l s x p.1 p.2).trans (congrFun (congrFun h p.2) p.1)

theorem base_nullity (l : K → ℕ) (s : I → ℕ) :
    finrank ℂ (ker (pathBase l s).mulVecLin)=∑ a : K, ∑ i : I, (s i-l a) := by
  let e := asMatrix l s
  let F : ker (pathBase l s).mulVecLin ≃ₗ[ℂ] ker (GroupedPathKernel.pairedLin s l) := {
    toFun := fun x => ⟨e x.val,(zero_iff l s _).mp x.property⟩
    invFun := fun X => ⟨e.symm X.val,(zero_iff l s _).mpr (by
      change e (e.symm X.val) ∈ _
      rw [e.apply_symm_apply]
      exact X.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
    map_add' := fun x y => Subtype.ext (map_add e _ _)
    map_smul' := fun c x => Subtype.ext (map_smul e _ _) }
  rw [F.finrank_eq,GroupedPathKernel.grouped_kernel_dimension,Finset.sum_comm]

theorem projection_kills (l : K → ℕ) (s : I → ℕ) (a : K) (i : I)
    (d : ℕ) (hs : s i ≤ d) (hl : d < l a) :
    ((readDiag (l a) (s i) d).comp (outBlock l s a i)).comp (pathBase l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro x
  change (readDiag _ _ _) (outBlock l s a i ((pathBase l s).mulVec x))=0
  rw [base_eval]
  exact LinearMap.congr_fun (read_kills hs hl) _
#print axioms base_nullity
#print axioms projection_kills
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- DonorProjection -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks CanonicalMatrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t : ℕ} {a : K} {i : I}

def place (ha : l a=t) (hi : s i=t+1) (u : In t (t+1)) : Output l × Input s :=
  (⟨a,⟨u.1.val,by omega⟩⟩,⟨i,⟨u.2.val,by omega⟩⟩)

def emitDonor (ha : l a=t) (hi : s i=t+1) (x : ℂ) : Output l × Input s → ℂ :=
  ∑ u : In t (t+1),Pi.single (place ha hi u) ((gapOne t x).val u)

theorem emit_apply (ha : l a=t) (hi : s i=t+1) (x : ℂ)
    (A : Matrix (Input l × Output s) (Output l × Input s) ℂ) (q : Input l × Output s) :
    (A *ᵥ emitDonor ha hi x) q =
    ∑ u : In t (t+1), A q (place ha hi u) * (gapOne t x).val u := by
  simp only [Matrix.mulVec,dotProduct,emitDonor,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact dotProduct_single _ _ _

theorem emit_ker (ha : l a=t) (hi : s i=t+1) (x : ℂ) :
    emitDonor ha hi x ∈ ker (pathBase l s).mulVecLin := by
  rw [mem_ker]
  funext q
  change (pathBase l s *ᵥ emitDonor ha hi x) q=0
  rw [emit_apply]
  rcases q with ⟨⟨b,y⟩,⟨j,z⟩⟩
  by_cases hb : b=a
  · subst b
    by_cases hj : j=i
    · subst j
      let r : Out t (t+1) := (⟨y.val,by omega⟩,⟨z.val,by omega⟩)
      have hz : pair t (t+1) *ᵥ (gapOne t x).val = 0 := (gapOne t x).property
      refine Eq.trans ?_ (congrFun hz r)
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro p _
      apply congrArg (fun z : ℂ => z * (gapOne t x).val p)
      simp [pathBase,place,selector,low,high,CanonicalMatrix.pair,Fin.ext_iff,r]
      split_ifs <;> first | ring1 | (exfalso;omega)
    · exact Finset.sum_eq_zero fun p _ => by
        simp [pathBase,place,selector,low,high,hj]
  · exact Finset.sum_eq_zero fun p _ => by
      simp [pathBase,place,selector,low,high,Ne.symm hb]

def changeMatrix (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) :=
  endpointCorrection (signedColumns l t C) (s:=s) (fun m n r => V m n r.val) t

theorem actual_anti (ha : l a=t) (hi : s i=t+1) (x : ℂ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ)
    (b : K) (j : I) (d : ℕ) (hl : d<l b) (hv : ∀ u,s j<u → V i j u=0) :
    readDiag (l b) (s j) d (outBlock l s b j
      (changeMatrix l s t C V *ᵥ emitDonor ha hi x)) = anti d (C a b) (V i j) * x := by
  refine Eq.trans ?_ (projected_delta hl t (C a b) (V i j) hv x)
  apply congrArg (readDiag (l b) (s j) d)
  funext q
  change (changeMatrix l s t C V *ᵥ emitDonor ha hi x) (⟨b,q.1⟩,⟨j,q.2⟩) = _
  rw [emit_apply]
  exact donor_action t a i ha hi C V b j x q
#print axioms emit_ker
#print axioms actual_anti
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- AllProjections -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments CanonicalMatrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t : ℕ}

abbrev Gives (l : K → ℕ) (s : I → ℕ) (t : ℕ) :=
  {p : K × I // l p.1=t ∧ s p.2=t+1}
abbrev Gets (l : K → ℕ) (s : I → ℕ) :=
  Σ b : K, Σ j : I, Fin (l b-s j)

def degree (r : Gets l s) := s r.2.1 + r.2.2.val

def projectAll (l : K → ℕ) (s : I → ℕ) :
    (Input l × Output s → ℂ) →ₗ[ℂ] (Gets l s → ℂ) :=
  LinearMap.pi fun r => (readDiag (l r.1) (s r.2.1) (degree r)).comp (outBlock l s r.1 r.2.1)

theorem killAll (l : K → ℕ) (s : I → ℕ) :
    (projectAll l s).comp (pathBase l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro x
  funext r
  exact LinearMap.congr_fun (projection_kills l s r.1 r.2.1 (degree r)
    (Nat.le_add_right _ _) (by unfold degree;have hh := r.2.2.isLt;omega)) x

def fromOne (p : Gives l s t) : ℂ →ₗ[ℂ] ker (pathBase l s).mulVecLin where
  toFun x := ⟨emitDonor p.property.1 p.property.2 x,emit_ker _ _ _⟩
  map_add' x y := by
    apply Subtype.ext
    change emitDonor _ _ (x+y) = emitDonor _ _ x + emitDonor _ _ y
    simp [emitDonor,map_add,Pi.single_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change emitDonor _ _ (c • x) = c • emitDonor _ _ x
    unfold emitDonor
    rw [Finset.smul_sum,map_smul]
    apply Finset.sum_congr rfl
    intro u _
    exact Pi.single_smul' _ c _

def feedAll (l : K → ℕ) (s : I → ℕ) (t : ℕ) :
    (Gives l s t → ℂ) →ₗ[ℂ] ker (pathBase l s).mulVecLin :=
  ∑ p : Gives l s t,(fromOne p).comp (LinearMap.proj p)

def antiTable (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) :
    Matrix (Gets l s) (Gives l s t) ℂ :=
  fun r p => anti (degree r) (C p.val.1 r.1) (V p.val.2 r.2.1)

theorem table_eq (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0) :
    (antiTable l s t C V).mulVecLin =
      (((projectAll l s).comp (changeMatrix l s t C V).mulVecLin).comp
        (ker (pathBase l s).mulVecLin).subtype).comp (feedAll l s t) := by
  apply LinearMap.ext
  intro x
  funext r
  simp only [LinearMap.comp_apply,feedAll,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  change (∑ p : Gives l s t, antiTable l s t C V r p * x p) = _
  apply Finset.sum_congr rfl
  intro p _
  exact (actual_anti p.property.1 p.property.2 (x p) C V r.1 r.2.1 (degree r)
    (by unfold degree; have hh := r.2.2.isLt;omega) (hv _ _)).symm

theorem base_deficit (l : K → ℕ) (s : I → ℕ) :
    finrank ℂ (Input l × Output s → ℂ) -
      finrank ℂ (range (pathBase l s).mulVecLin)=∑ a : K,∑ i : I, (l a-s i) := by
  have hd : Fintype.card (Input l × Output s) + (∑ a : K,∑ i : I, (s i-l a)) =
      Fintype.card (Output l × Input s) + (∑ a : K,∑ i : I, (l a-s i)) := by
    simp only [Fintype.card_prod,Input,Output,Fintype.card_sigma,Fintype.card_fin,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i a => l a * (s i+1)),
      Finset.sum_comm (f:=fun i a => (l a+1) * s i)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  have hr := finrank_range_add_finrank_ker (pathBase l s).mulVecLin
  rw [base_nullity,Module.finrank_pi] at hr
  rw [Module.finrank_pi]
  omega

theorem paths_of_table (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0)
    (hr : (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      (pathBase l s + θ • changeMatrix l s t C V).rank =
       min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  obtain ⟨θ,hθ,ht,hh⟩ := projected_transfer (pathBase l s).mulVecLin
    (changeMatrix l s t C V).mulVecLin (projectAll l s) (killAll l s)
    (antiTable l s t C V).mulVecLin (feedAll l s t) LinearMap.id (table_eq l s t C V hv)
    (by rw [base_nullity,base_deficit];exact hr) bad hb
  refine ⟨θ,hθ,ht,?_⟩
  have sm : (θ • changeMatrix l s t C V).mulVecLin=θ • (changeMatrix l s t C V).mulVecLin := by
    apply LinearMap.ext
    intro x
    exact Matrix.smul_mulVec θ _ x
  rw [Matrix.rank,Matrix.mulVecLin_add,sm]
  simpa only [Module.finrank_pi] using hh
#print axioms table_eq
#print axioms paths_of_table
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- PathsToChart -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S]

/-- From the secondary anti-diagonal rank calculation to full rank of
the same matrix that also realizes the node and shared-label conditions. -/
theorem chart_of_table (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0)
    (hr : (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)))
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + (endpointSet l t).card ≤ Fintype.card (Input l)*2)
    (cap : (endpointSet l t).card + Fintype.card S ≤
      Fintype.card (Output l)*5 + Fintype.card (Input l)*2)
    (bad : Set ℂ) (hbad : bad.Finite) :
    let U := endpointSet l t
    ∃ (θ : ℂ) (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ)
      (z : Input s → ℂ) (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ), θ≠0 ∧ θ∉bad ∧
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (selectedSum (leftArrays (leftData (assign U (signedColumns l t C) θ))) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  intro U
  obtain ⟨θ,hθ,hb,hθr⟩ := paths_of_table l s t C V hv hr bad hbad
  obtain ⟨beta,x,z,A,u,hx,hn,hA,hu,hz,hdis,hfit,hfitr⟩ :=
    actual_endpoints U (signedColumns l t C) (signed_supported l t C) θ
      (fun m n w => V m n w.val) t r slots cap
  refine ⟨θ,beta,x,z,A,u,hθ,hb,hx,hn,hA,hu,hz,hdis,hfit,le_antisymm
    (le_min (Matrix.rank_le_card_width _) (Matrix.rank_le_card_height _)) ?_⟩
  rw [← hθr]
  exact hfitr
#print axioms chart_of_table
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- FullPathChart -/
/- ProjectedColumns -/

/-! A criterion for realizing the projected table, tested only on the
coordinate directions of the physical map. The chosen rows or columns
need not be known in advance to exhaust either index type. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t n h k w d : ℕ}

theorem table_upper (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0) :
    (antiTable l s t C V).rank ≤
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)) := by
  let A := (pathBase l s).mulVecLin
  let B := (changeMatrix l s t C V).mulVecLin
  let U := ((projectAll l s).comp B).comp (ker A).subtype
  have hu : (antiTable l s t C V).rank ≤ finrank ℂ (range U) := by
    rw [Matrix.rank,table_eq _ _ _ _ _ hv]
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨feedAll l s t v,rfl⟩
  rw [← base_nullity,← base_deficit]
  apply le_trans hu
  apply le_min U.finrank_range_le
  obtain ⟨θ,_,_,hr⟩ := projected_rank A B (projectAll l s) (killAll l s) ∅ Set.finite_empty
  have hh := hr.trans (Submodule.finrank_le (range (A+θ • B)))
  change finrank ℂ (range A) + finrank ℂ (range U) ≤ _ at hh
  change _ ≤ _ - finrank ℂ (range A)
  omega

abbrev Tags (h k : ℕ) := Fin h ⊕ Fin k

def unitSource (i : Fin n) (r : Tags h k) : Source n h k :=
  (fun u => if i=u.1 ∧ r=.inl u.2 then 1 else 0,
   fun u => if i=u.1 ∧ r=.inr u.2 then 1 else 0)

def inputAt (x : Source n h k) (i : Fin n) : Tags h k → ℂ :=
  Sum.elim (atRow x.1 i) (atRow x.2 i)

theorem source_sum (x : Source n h k) :
    (∑ i : Fin n,∑ r : Tags h k,inputAt x i r • unitSource i r)=x := by
  apply Prod.ext
  · funext u
    simp [Prod.fst_sum,Finset.sum_apply,unitSource,ite_and,
      inputAt,atRow]
  · funext u
    simp [Prod.snd_sum,Finset.sum_apply,unitSource,ite_and,
      inputAt,atRow]

structure ReadRows (l : K → ℕ) (s : I → ℕ) (n h w d : ℕ) where
  short : Fin (2*w) × Fin h → Gets l s
  long : Fin n × Fin h → Gets l s
  middle : Fin d → Gets l s

def ReadRows.pick (J : ReadRows l s n h w d) :
    (Gets l s → ℂ) →ₗ[ℂ] Rows n h w d :=
  ((LinearMap.funLeft ℂ ℂ J.short).prod (LinearMap.funLeft ℂ ℂ J.long)).prod
    (LinearMap.funLeft ℂ ℂ J.middle)

theorem columns_le (M : Matrix (Gets l s) (Gives l s t) ℂ)
    (J : ReadRows l s n h w d) (g : Fin n → Tags h k → Gives l s t)
    (R : Source n h k →ₗ[ℂ] Rows n h w d)
    (he : ∀ i r, R (unitSource i r)=J.pick (fun u => M u (g i r))) :
    finrank ℂ (range R) ≤ M.rank := by
  have h : range R ≤ (range M.mulVecLin).map J.pick := by
    rintro _ ⟨x,rfl⟩
    rw [← source_sum x,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul,he]
    apply Submodule.smul_mem
    refine ⟨_,?_,rfl⟩
    refine ⟨Pi.single (g i r) 1,?_⟩
    funext u
    change (M *ᵥ Pi.single (g i r) 1) u=M u (g i r)
    rw [Matrix.mulVec_single_one]
    rfl
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
#print axioms columns_le
#print axioms table_upper
end
end ResearchVerification.Friedland.RectH2.Chain

/- PathShapes -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching WeightedMoments
noncomputable section
set_option maxHeartbeats 3800000
variable {h k n w e t : ℕ}

abbrev Wide (h k e : ℕ) := (Fin h ⊕ Fin k) ⊕ (Fin e ⊕ Fin h)
abbrev Narrow (n w : ℕ) := Fin n ⊕ Fin w

def highL (h k e t : ℕ) : Wide h k e → ℕ :=
  Sum.elim (fun _ => t) (Sum.elim (fun _ => t+1) (fun _ => t+2))
def highS (n w t : ℕ) : Narrow n w → ℕ :=
  Sum.elim (fun _ => t+1) (fun _ => t)
def lowL (n w t : ℕ) : Narrow n w → ℕ :=
  Sum.elim (fun _ => t) (fun _ => t+1)
def lowS (h k e t : ℕ) : Wide h k e → ℕ :=
  Sum.elim (fun _ => t+1) (Sum.elim (fun _ => t) (fun _ => t-1))

theorem high_shape (h k n w e t : ℕ) :
    (∑ a : Wide h k e,∑ i : Narrow n w, (highS n w t i-highL h k e t a))=(h+k)*n ∧
    (∑ a : Wide h k e,∑ i : Narrow n w, (highL h k e t a-highS n w t i))=h*n+2*h*w+e*w := by
  simp [Fintype.sum_sum_type,highS,highL,Wide,Narrow]
  ring1

theorem low_shape (h k n w e t : ℕ) (ht : 3≤t) :
    (∑ a : Narrow n w,∑ i : Wide h k e, (lowS h k e t i-lowL n w t a))=(h+k)*n ∧
    (∑ a : Narrow n w,∑ i : Wide h k e, (lowL n w t a-lowS h k e t i))=h*n+2*h*w+e*w := by
  have h0 : t-1-t=0 := by omega
  have h1 : t-(t-1)=1 := by omega
  have h2 : t+1-(t-1)=2 := by omega
  have h3 : t-1-(t+1)=0 := by omega
  simp [Fintype.sum_sum_type,lowS,lowL,Wide,Narrow,h0,h1,h2,h3]
  all_goals first | ring1 | constructor <;> ring1

theorem slots_auto {K : Type} [Fintype K] [DecidableEq K] (l : K → ℕ)
    (hl : ∀ k,2≤l k) (t : ℕ) :
    Fintype.card (Output l)+(endpointSet l t).card ≤ Fintype.card (Input l)*2 := by
  have hh : 2 * Fintype.card K ≤ ∑ k,l k := by
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hl k)
  have hc := endpoint_count l t
  simp only [Input,Output,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  omega

#print axioms high_shape
#print axioms low_shape
#print axioms slots_auto
end
end ResearchVerification.Friedland.RectH2.Chain

/- SampleBasis -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 7000
variable {n N F H k w d : ℕ}

def row₀ (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (r : Tags (H+1) k) :=
  E (top p 0 (fun j => if r=.inl j then 1 else 0),fun j => if r=.inr j then 1 else 0)
def row₁ (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (r : Tags (H+1) k) :=
  coeff₁ p E (fun j => if r=.inl j then 1 else 0)
def row₂ (r : Tags (H+1) k) (j : Fin (H+1)) : ℂ := if r=.inl j then 1 else 0

def firstFamily (low : Bool) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (r : Tags (H+1) k) (j : Fin (H+1)) :=
  if low then lowV (row₀ p E r j) (row₁ p E r j) (row₂ r j)
  else highC (row₀ p E r j) (row₁ p E r j) (row₂ r j)

def secondFamily (low : Bool) (t : ℕ) (z : ℂ) :=
  if low then lowC t z else highV t z

def tailFamily (t : ℕ) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) (i : Fin n) (u : Fin w) :=
  tailV t (M (leftId u) i) (M (rightId u) i)
    (if h : u.val<d then D ⟨u.val,h⟩ i else 0) ε

variable (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ)
    (i : Fin n) (r : Tags (H+1) k)

theorem on_row :
    coeff₀ p E (unitSource i r) i=row₀ p E r ∧
    coeff₁ p E (atRow (unitSource i r).1 i)=row₁ p E r ∧
    ∀ j,(unitSource i r).1 (i,j)=row₂ r j := by
  unfold coeff₀ row₀ row₁ atRow
  simp [unitSource,row₂]

theorem other_row (b : Fin n) (he : i≠b) :
    coeff₀ p E (unitSource i r) b=0 ∧
    coeff₁ p E (atRow (unitSource i r).1 b)=0 ∧
    ∀ j,(unitSource i r).1 (b,j)=0 := by
  have h (u : Fin 3) : top p u 0=0 := by funext j;simp [top]
  unfold coeff₀ coeff₁ atRow
  simp [unitSource,he,show (fun _ : Fin (H+1) => (0:ℂ))=0 from rfl,
    show (fun _ : Fin k => (0:ℂ))=0 from rfl,h]

theorem anti_first_zero (a : ℕ) (z : ℕ → ℂ) : anti a 0 z=0 := by simp [anti]

include ht in
theorem basis_short (u : Fin (2*w)) (j : Fin (H+1)) :
    (physical low t p E M D ε (unitSource i r)).1.1 (u,j) =
    anti (shortD (shortS low t) (isSecond u))
      (firstFamily low p E r j) (tailFamily t M D ε i (shortId u)) := by
  unfold physical
  dsimp only
  rw [Finset.sum_eq_single i]
  · obtain ⟨h0,h1,h2⟩ := on_row p E i r
    rw [short_sample low _ t ht,h0,h1,h2,mul_one]
    cases low <;> cases he : isSecond u <;>
      simp [firstFamily,tailFamily,shortEntry,shortD,shortS,fill,shortId,leftId,rightId,secondId,
        show t-1+1=t by omega] <;> rfl
  · intro b _ hb
    obtain ⟨h0,h1,h2⟩ := other_row p E i r b (Ne.symm hb)
    rw [short_sample low _ t ht,h0,h1,h2]
    cases low <;> simp [shortEntry,highC,lowV,pulse,anti]
  · simp

include ht in
theorem basis_long (b : Fin n) (j : Fin (H+1)) :
    (physical low t p E M D ε (unitSource i r)).1.2 (b,j) =
    anti (longS low t) (firstFamily low p E r j)
      (if i=b then secondFamily low t (p.l i) else 0) := by
  unfold physical
  dsimp only
  rw [long_sample low t ht,mul_one]
  by_cases he : i=b
  · subst b
    obtain ⟨h0,h1,h2⟩ := on_row p E i r
    rw [h0,h1,h2,if_pos rfl]
    cases low <;> rfl
  · obtain ⟨h0,h1,h2⟩ := other_row p E i r b he
    rw [h0,h1,h2,if_neg he]
    cases low <;> simp [longEntry,highC,lowV,pulse,anti]

theorem basis_middle (u : Fin d) (hu : u.val < w) :
    (physical low t p E M D ε (unitSource i r)).2 u =
      anti t (pulse t (row₂ r (Fin.last H))) (tailFamily t M D ε i ⟨u.val,hu⟩) := by
  unfold physical
  dsimp only
  rw [Finset.sum_eq_single i]
  · obtain ⟨_,_,h2⟩ := on_row p E i r
    rw [middle_sample,h2,mul_one]
    simp [tailFamily,hu,leftId,rightId]
  · intro b _ hb
    obtain ⟨_,_,h2⟩ := other_row p E i r b (Ne.symm hb)
    rw [middle_sample,h2]
    simp [anti,pulse]
  · simp
#print axioms basis_short
#print axioms basis_long
#print axioms basis_middle
end
end ResearchVerification.Friedland.RectH2.Chain

/- PathCoefficients -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {n N F H k w e : ℕ}

def wideCoeff (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) :
    Wide (H+1) k e → Wide (H+1) k e → ℕ → ℂ
  | .inl r,.inr (.inr j) => firstFamily low p E r j
  | .inl r,.inr (.inl _) => pulse t (row₂ r (Fin.last H))
  | _,_ => 0

def thinCoeff (low : Bool) (t : ℕ) (p : Params n N F (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ) :
    Narrow n w → Narrow n w → ℕ → ℂ
  | .inl i,.inl b => if i=b then secondFamily low t (p.l i) else 0
  | .inl i,.inr u => tailFamily t M D ε i u
  | _,_ => 0

theorem wide_support (t : ℕ) (ht : 3≤t) (e : ℕ)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (a b : Wide (H+1) k e) (u : ℕ) (hu : lowS (H+1) k e t b<u) :
    wideCoeff true t e p E a b u=0 := by
  rcases a with a|a
  · rcases b with b|b|b
    · rfl
    · change t<u at hu
      simp [wideCoeff,pulse,show u≠t by omega]
    · exact low_support t ht _ _ _ u hu
  · rcases b with b|b|b <;> rfl

theorem thin_support (t : ℕ) (p : Params n N F (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ)
    (a b : Narrow n w) (u : ℕ) (hu : highS n w t b<u) :
    thinCoeff false t p M D ε a b u=0 := by
  rcases a with a|a
  · rcases b with b|b
    · change t+1<u at hu
      by_cases h : a=b
      · simp [thinCoeff,h,secondFamily,highV,pulse,
          show u≠t-2 by omega,show u≠t-3 by omega,show u≠t by omega]
      · simp [thinCoeff,h]
    · exact tail_support t _ _ _ _ u hu
  · rcases b with b|b <;> rfl

def middlePos (he : e≤1) (r : Fin (e*w)) : Fin w :=
  ⟨r.val, lt_of_lt_of_le r.isLt (by simpa using Nat.mul_le_mul_right w he)⟩
def middleTag (r : Fin (e*w)) : Fin e :=
  ⟨0,Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt)⟩

def readingHigh (H k n w e t : ℕ) (he : e≤1) :
    ReadRows (highL (H+1) k e t) (highS n w t) n (H+1) w (e*w) where
  short r := ⟨.inr (.inr r.2),.inr (shortId r.1),
    ⟨if isSecond r.1 then 1 else 0,by change _ < t+2-t;split <;> omega⟩⟩
  long r := ⟨.inr (.inr r.2),.inl r.1,⟨0,by change 0<t+2-(t+1);omega⟩⟩
  middle r := ⟨.inr (.inl (middleTag r)),.inr (middlePos he r),⟨0,by change 0<t+1-t;omega⟩⟩

def readingLow (H k n w e t : ℕ) (he : e≤1) (ht : 3≤t) :
    ReadRows (lowL n w t) (lowS (H+1) k e t) n (H+1) w (e*w) where
  short r := ⟨.inr (shortId r.1),.inr (.inr r.2),
    ⟨if isSecond r.1 then 1 else 0,by change _ < t+1-(t-1);split <;> omega⟩⟩
  long r := ⟨.inl r.1,.inr (.inr r.2),⟨0,by change 0<t-(t-1);omega⟩⟩
  middle r := ⟨.inr (middlePos he r),.inr (.inl (middleTag r)),⟨0,by change 0<t+1-t;omega⟩⟩
#print axioms wide_support
#print axioms thin_support
end
end ResearchVerification.Friedland.RectH2.Chain

/- RankOfPhysical -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
variable {n N F H k w e : ℕ}

def sendHigh (w e t : ℕ) (i : Fin n) (r : Tags (H+1) k) :
    Gives (highL (H+1) k e t) (highS n w t) t :=
  ⟨(.inl r,.inl i),rfl,rfl⟩
def sendLow (w e t : ℕ) (i : Fin n) (r : Tags (H+1) k) :
    Gives (lowL n w t) (lowS (H+1) k e t) t :=
  ⟨(.inl i,.inl r),rfl,rfl⟩

variable (t : ℕ) (ht : 3≤t) (he : e≤1)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ)

def tableHigh := antiTable (highL (H+1) k e t) (highS n w t) t
  (wideCoeff false t e p E) (thinCoeff false t p M D ε)
def tableLow := antiTable (lowL n w t) (lowS (H+1) k e t) t
  (thinCoeff true t p M D ε) (wideCoeff true t e p E)

include ht in
theorem high_col (i : Fin n) (r : Tags (H+1) k) :
    physical false t p E M D ε (unitSource i r) =
      (readingHigh H k n w e t he).pick (fun u => tableHigh t p E M D ε u (sendHigh w e t i r)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext z
    rcases z with ⟨u,j⟩
    rw [basis_short false t ht]
    change anti (shortD t (isSecond u)) _ _ =
      anti (t + (if isSecond u then 1 else 0)) _ _
    cases h : isSecond u <;> rfl
  · funext z
    rcases z with ⟨b,j⟩
    rw [basis_long false t ht]
    rfl
  · funext u
    rw [basis_middle false t p E M D ε i r u (middlePos he u).isLt]
    rfl

theorem low_col (i : Fin n) (r : Tags (H+1) k) :
    physical true t p E M D ε (unitSource i r) =
      (readingLow H k n w e t he ht).pick (fun u => tableLow t p E M D ε u (sendLow w e t i r)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext z
    rcases z with ⟨u,j⟩
    rw [basis_short true t ht,anti_swap]
    change anti (shortD (t-1) (isSecond u)) _ _ =
      anti (t-1 + (if isSecond u then 1 else 0)) _ _
    cases h : isSecond u <;> rfl
  · funext z
    rcases z with ⟨b,j⟩
    rw [basis_long true t ht,anti_swap]
    rfl
  · funext u
    rw [basis_middle true t p E M D ε i r u (middlePos he u).isLt,anti_swap]
    rfl

include ht he in
theorem high_of_physical (R : Source n (H+1) k →ₗ[ℂ] Rows n (H+1) w (e*w))
    (hR : ∀ x, R x=physical false t p E M D ε x)
    (hr : finrank ℂ (range R)=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) :
    (tableHigh t p E M D ε).rank=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w) := by
  obtain ⟨hu,hv⟩ := high_shape (H+1) k n w e t
  refine le_antisymm ?_ ?_
  · rw [← hu,← hv]
    exact table_upper _ _ _ _ _ (thin_support t p M D ε)
  · rw [← hr]
    exact columns_le _ (readingHigh H k n w e t he) (sendHigh w e t) R
      (fun i r => (hR _).trans (high_col t ht he p E M D ε i r))

include ht he in
theorem low_of_physical (R : Source n (H+1) k →ₗ[ℂ] Rows n (H+1) w (e*w))
    (hR : ∀ x, R x=physical true t p E M D ε x)
    (hr : finrank ℂ (range R)=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) :
    (tableLow t p E M D ε).rank=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w) := by
  obtain ⟨hu,hv⟩ := low_shape (H+1) k n w e t ht
  refine le_antisymm ?_ ?_
  · rw [← hu,← hv]
    exact table_upper _ _ _ _ _ (wide_support t ht e p E)
  · rw [← hr]
    exact columns_le _ (readingLow H k n w e t he ht) (sendLow w e t) R
      (fun i r => (hR _).trans (low_col t ht he p E M D ε i r))
#print axioms high_of_physical
#print axioms low_of_physical
end
end ResearchVerification.Friedland.RectH2.Chain

/- UnbalancedChart -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S]

def GoodTable (l : K → ℕ) (s : I → ℕ) (t : ℕ) : Prop :=
  ∃ (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ), (∀ i j u,s j<u → V i j u=0) ∧
    (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i))

def ChartWitness (l : K → ℕ) (s : I → ℕ) (t : ℕ) (r : S ↪ Nodes (Output s) (Input s)) : Prop :=
  let U := endpointSet l t
  ∃ (C : K → K → ℕ → ℂ) (θ : ℂ) (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ)
      (z : Input s → ℂ) (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ), θ≠0 ∧
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (selectedSum (leftArrays (leftData (assign U (signedColumns l t C) θ))) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s))

theorem GoodTable.realize {l : K → ℕ} {s : I → ℕ} {t : ℕ} (g : GoodTable l s t)
    (hl : ∀ a,2≤l a) (r : S ↪ Nodes (Output s) (Input s))
    (cap : (endpointSet l t).card + Fintype.card S ≤
      Fintype.card (Output l)*5 + Fintype.card (Input l)*2) :
    ChartWitness l s t r := by
  obtain ⟨C,V,hv,hr⟩ := g
  obtain ⟨θ,beta,x,z,A,u,hθ,_,h⟩ := chart_of_table l s t C V hv hr r (slots_auto l hl t)
    cap ∅ Set.finite_empty
  exact ⟨C,θ,beta,x,z,A,u,hθ,h⟩

variable (h k n w e t : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) (ht : 3≤t)
include he hk hw hk' hn' ht

theorem unbalanced_tables :
    GoodTable (highL h k e t) (highS n w t) t ∧ GoodTable (lowL n w t) (lowS h k e t) t := by
  obtain ⟨H,rfl⟩ : ∃ H,h=H+1 := ⟨h-1,by omega⟩
  obtain ⟨p,E,M,D,_,_,_,_,_,ha⟩ := physical_rank (H+1) k n w e he hk hw hk' hn'
  constructor
  · obtain ⟨ε,R,_,_,hR,hr⟩ := ha false t ht ∅ Set.finite_empty
    refine ⟨wideCoeff false t e p E,thinCoeff false t p M D ε,thin_support t p M D ε,?_⟩
    obtain ⟨h1,h2⟩ := high_shape (H+1) k n w e t
    rw [h1,h2]
    exact high_of_physical t ht he p E M D ε R hR hr
  · obtain ⟨ε,R,_,_,hR,hr⟩ := ha true t ht ∅ Set.finite_empty
    refine ⟨thinCoeff true t p M D ε,wideCoeff true t e p E,wide_support t ht e p E,?_⟩
    obtain ⟨h1,h2⟩ := low_shape (H+1) k n w e t ht
    rw [h1,h2]
    exact low_of_physical t ht he p E M D ε R hR hr

theorem high_chart (r : S ↪ Nodes (Output (highS n w t)) (Input (highS n w t)))
    (cap : (endpointSet (highL h k e t) t).card + Fintype.card S ≤
      Fintype.card (Output (highL h k e t))*5 + Fintype.card (Input (highL h k e t))*2) :
    ChartWitness (highL h k e t) (highS n w t) t r := by
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).1.realize _ r cap
  rintro (u|u|u) <;> simp [highL] <;> omega

theorem low_chart (r : S ↪ Nodes (Output (lowS h k e t)) (Input (lowS h k e t)))
    (cap : (endpointSet (lowL n w t) t).card + Fintype.card S ≤
      Fintype.card (Output (lowL n w t))*5 + Fintype.card (Input (lowL n w t))*2) :
    ChartWitness (lowL n w t) (lowS h k e t) t r := by
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).2.realize _ r cap
  rintro (u|u) <;> simp [lowL] <;> omega
#print axioms unbalanced_tables
#print axioms high_chart
#print axioms low_chart
end
end ResearchVerification.Friedland.RectH2.Chain

/- SharedNodes -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4000000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem out_size (l : K → ℕ) :
    Fintype.card (Output l)=Fintype.card (Input l)+Fintype.card K := by
  simp [Input,Output,Fintype.card_sigma,Finset.sum_add_distrib]

theorem nodes_size (B L : Type) [Fintype B] [Fintype L] :
    Fintype.card (Nodes B L)=4*Fintype.card B+Fintype.card L := by
  simp [Nodes,Index,lengths,Fintype.card_sigma,Fintype.sum_sum_type,mul_comm]

def allShared (l : K → ℕ) (s : I → ℕ) (t : ℕ) :=
  ChartWitness l s t (Function.Embedding.refl (Nodes (Output s) (Input s)))

theorem GoodTable.all_shared {l : K → ℕ} {s : I → ℕ} {t : ℕ}
    (g : GoodTable l s t) (hl : ∀ a,2≤l a)
    (A G B D : ℕ) (hA : Fintype.card (Output l)=A) (hG : Fintype.card (Input l)=G)
    (hB : Fintype.card (Output s)=B) (hD : Fintype.card (Input s)=D)
    (hcap : 5*A+2*G-(4*B+D) ≥ A-G) (hpos : G<A) :
    allShared l s t := by
  apply g.realize hl
  have hc := endpoint_count l t
  have hz := out_size l
  rw [nodes_size]
  omega

theorem high_sizes (h k n w e t : ℕ) :
    Fintype.card (Input (highL h k e t))=t*(2*h+e+k)+(2*h+e) ∧
    Fintype.card (Output (highL h k e t))=t*(2*h+e+k)+(2*h+e)+(2*h+e+k) ∧
    Fintype.card (Input (highS n w t))=t*(n+w)+n ∧
    Fintype.card (Output (highS n w t))=t*(n+w)+n+(n+w) := by
  rw [out_size,out_size]
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [Wide,Narrow,Fintype.sum_sum_type,highL,highS]
  all_goals repeat' first | constructor | ring1

theorem low_sizes (h k n w e t : ℕ) (ht : 3≤t) :
    Fintype.card (Input (lowL n w t))=t*(n+w)+w ∧
    Fintype.card (Output (lowL n w t))=t*(n+w)+w+(n+w) ∧
    Fintype.card (Input (lowS h k e t))=t*(2*h+e+k)+k ∧
    Fintype.card (Output (lowS h k e t))=t*(2*h+e+k)+k+(2*h+e+k) := by
  rw [out_size,out_size]
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [Wide,Narrow,Fintype.sum_sum_type,lowL,lowS]
  have hsub : h*(t-1)+h=h*t := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  all_goals repeat' first | constructor | ring1 | nlinarith
#print axioms GoodTable.all_shared
#print axioms high_sizes
#print axioms low_sizes
end
end ResearchVerification.Friedland.RectH2.Chain

/- AllUnbalanced -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4000000
variable (h k n w e t : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) (ht : 3≤t)
include he hk hw hk' hn' ht

theorem high_all (A G B D : ℕ)
    (ha : A=G+(2*h+e+k)) (hg : G=t*(2*h+e+k)+(2*h+e))
    (hb : B=D+(n+w)) (hd : D=t*(n+w)+n)
    (cap : 5*A+2*G-(4*B+D)≥A-G) :
    allShared (highL h k e t) (highS n w t) t := by
  obtain ⟨hg',ha',hd',hb'⟩ := high_sizes h k n w e t
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).1.all_shared _ A G B D
    (by rw [ha',ha,hg]) (hg'.trans hg.symm) (by rw [hb',hb,hd]) (hd'.trans hd.symm)
    cap (by omega)
  rintro (u|u|u) <;> simp [highL] <;> omega

theorem low_all (A G B D : ℕ)
    (ha : A=G+(n+w)) (hg : G=t*(n+w)+w)
    (hb : B=D+(2*h+e+k)) (hd : D=t*(2*h+e+k)+k)
    (cap : 5*A+2*G-(4*B+D)≥A-G) :
    allShared (lowL n w t) (lowS h k e t) t := by
  obtain ⟨hg',ha',hd',hb'⟩ := low_sizes h k n w e t ht
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).2.all_shared _ A G B D
    (by rw [ha',ha,hg]) (hg'.trans hg.symm) (by rw [hb',hb,hd]) (hd'.trans hd.symm)
    cap (by omega)
  rintro (u|u) <;> simp [lowL] <;> omega
#print axioms high_all
#print axioms low_all
end
end ResearchVerification.Friedland.RectH2.Chain

/- BindLeft -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix Function WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
variable {A G B L S : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype L] [Fintype S]
    [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq L]
    {J : A → Type} [∀ a,Fintype (J a)]

def leftEvaluations (idx : ∀ a,J a → Fin 5) (w : Locations A G → ℂ)
    (γ : A → G → Fin 2 → ℂ)
    (W : Matrix (TriangularLeftChart.Nodes A G) (TriangularLeftChart.Nodes A G) ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (F : Reader A G) (g : G) (a : A) (j : Fin 2 ⊕ J a) :=
  (F.mulVec (jointColumn (xOf w) (zOf w) γ W (fun k => u (.inl k)) idx a j)) ⟨.inr g,0⟩

omit [Fintype S] in
theorem bind_left (idx : ∀ a,J a → Fin 5) (r : S ↪ TriangularRightChart.Nodes B L)
    (u : Fin 2 ⊕ Sigma J → ℂ) (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (TriangularRightChart.Nodes B L) (TriangularRightChart.Nodes B L) ℂ)
    (p : G → ∀ a,Fin 2 ⊕ J a → ℂ)
    (hfit : Fits (L:=G) idx r (TriangularRightChart.nodes x z) u) :
    ∃ (w : Locations A G → ℂ) (share : S ↪ Locations A G)
      (γ : A → G → Fin 2 → ℂ)
      (W : Matrix (TriangularLeftChart.Nodes A G) (TriangularLeftChart.Nodes A G) ℂ)
      (F : Reader A G),
      Injective w ∧ (∀ y,w y≠0) ∧ (∀ y j,w y≠u (.inl j)) ∧
      (∀ a j,xOf w a (idx a j)=u (.inr ⟨a,j⟩)) ∧
      (∀ y n,w y=TriangularRightChart.nodes x z n ↔ ∃ s,share s=y ∧ r s=n) ∧
      W*TriangularLeftChart.chart (xOf w) (zOf w) γ=1 ∧ Fixed F ∧
      leftEvaluations idx w γ W u F=p ∧
      selectedSum (leftArrays (leftEvaluations idx w γ W u F)) beta x z V u =
        selectedSum (leftArrays p) beta x z V u := by
  obtain ⟨w,share,hi,hz,hu,hc,hs,γ,W,hW,hset⟩ := hfit
  obtain ⟨F,h1,h2,h3,h4,hF⟩ := hset p
  have e : leftEvaluations idx w γ W u F=p :=
    funext fun g => funext fun a => funext fun j => hF g a j
  exact ⟨w,share,γ,W,F,hi,hz,hu,hc,hs,hW,⟨h1,h2,h3,h4⟩,e,by rw [e]⟩
#print axioms bind_left
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

/- ChartReader -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {l : K → ℕ} {s : I → ℕ} {t : ℕ} {r : S ↪ Nodes (Output s) (Input s)}

theorem ChartWitness.reader (h : ChartWitness l s t r) :
    let U := endpointSet l t
    let idx := fun a => (chosen U a : OneAt U a → Fin 5)
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ)
      (w : TriangularLeftChart.Locations (Output l) (Input l) → ℂ)
      (share : S ↪ TriangularLeftChart.Locations (Output l) (Input l))
      (γ : Output l → Input l → Fin 2 → ℂ)
      (W : Matrix (TriangularLeftChart.Nodes (Output l) (Input l))
        (TriangularLeftChart.Nodes (Output l) (Input l)) ℂ)
      (F : TriangularLeftChart.Reader (Output l) (Input l)),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      Function.Injective w ∧ (∀ y,w y≠0) ∧ (∀ y j,w y≠u (.inl j)) ∧
      (∀ a j,TriangularLeftChart.xOf w a (idx a j)=u (.inr ⟨a,j⟩)) ∧
      (∀ y n,w y=nodes x z n ↔ ∃ k,share k=y ∧ r k=n) ∧
      W*TriangularLeftChart.chart (TriangularLeftChart.xOf w) (TriangularLeftChart.zOf w) γ=1 ∧
      TriangularLeftChart.Fixed F ∧
      (selectedSum (leftArrays (TriangularLeftChart.leftEvaluations idx w γ W u F)) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  intro U idx
  obtain ⟨C,θ,beta,x,z,A,u,_,hx,hn,hA,hu,hz,hdis,hfit,hr⟩ := h
  obtain ⟨w,share,γ,W,F,hw,h0,h1,h2,h3,hW,hF,_,hm⟩ :=
    TriangularLeftChart.bind_left idx r u beta x z A (leftData (assign U (signedColumns l t C) θ)) hfit
  exact ⟨beta,x,z,A,u,w,share,γ,W,F,hx,hn,hA,hu,hz,hdis,hw,h0,h1,h2,h3,hW,hF,by rw [hm];exact hr⟩
#print axioms ChartWitness.reader
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- ChartDimensions -/
/-! Apply the charts to the exact path sizes from §4 of the unbalanced-chain
paper. This includes the cases not needing a secondary correction. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def AtSize (A G B D : ℕ) : Prop :=
  ∃ (K I : Type) (_ : Fintype K) (_ : Fintype I) (_ : DecidableEq K) (_ : DecidableEq I)
      (l : K → ℕ) (s : I → ℕ) (t : ℕ),
    Fintype.card (Output l)=A ∧ Fintype.card (Input l)=G ∧
    Fintype.card (Output s)=B ∧ Fintype.card (Input s)=D ∧ allShared l s t

theorem ordered {K I : Type} [Fintype K] [Fintype I] [DecidableEq K] [DecidableEq I]
    (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (h : (∀ a i,l a ≤ s i) ∨ (∀ a i,s i ≤ l a)) : GoodTable l s t := by
  let C : K → K → ℕ → ℂ := 0
  let V : I → I → ℕ → ℂ := 0
  have hv : ∀ i j u,s j<u → V i j u=0 := fun _ _ _ _ => rfl
  refine ⟨C,V,hv,le_antisymm (table_upper _ _ _ _ _ hv) ?_⟩
  rcases h with h|h
  · apply le_trans (min_le_right _ _)
    have hz (a i) : l a - s i = 0 := Nat.sub_eq_zero_of_le (h a i)
    simp [hz]
  · apply le_trans (min_le_left _ _)
    have hz (a i) : s i - l a = 0 := Nat.sub_eq_zero_of_le (h a i)
    simp [hz]

theorem even_sizes (x y t : ℕ) :
    Fintype.card (Input (highS x y t))=t*(x+y)+x ∧
    Fintype.card (Output (highS x y t))=t*(x+y)+x+(x+y) := by
  obtain ⟨_,_,h1,h2⟩ := high_sizes 0 0 x y 0 t
  exact ⟨h1,h2⟩

theorem balanced_at (A G B D x y z w t u : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=u*(z+w)+z)
    (ht : 3≤t) (hpos : G<A) (hc : 5*A+2*G-(4*B+D)≥A-G)
    (hh : t≠u ∨ x=0 ∨ z=0) : AtSize A G B D := by
  obtain ⟨hg,ha⟩ := even_sizes x y t
  obtain ⟨hd,hb⟩ := even_sizes z w u
  rw [← hG] at hg ha
  rw [← hD] at hd hb
  rw [← hA] at ha
  rw [← hB] at hb
  refine ⟨Narrow x y,Narrow z w,inferInstance,inferInstance,inferInstance,inferInstance,
    highS x y t,highS z w u,t,ha,hg,hb,hd,?_⟩
  have H : (∀ a i,highS x y t a≤highS z w u i) ∨ (∀ a i,highS z w u i≤highS x y t a) := by
    rcases lt_trichotomy t u with lt|eq|gt
    · left
      rintro (a|a) (i|i) <;> simp [highS] <;> omega
    · subst u
      rcases hh with ne|rfl|rfl
      · exact (ne rfl).elim
      · left
        rintro (a|a) (i|i) <;> first | exact Fin.elim0 a | simp [highS]
      · right
        rintro (a|a) (i|i) <;> first | exact Fin.elim0 i | simp [highS]
    · right
      rintro (a|a) (i|i) <;> simp [highS] <;> omega
  refine (ordered _ _ t H).all_shared ?_ A G B D ha hg hb hd hc hpos
  rintro (a|a) <;> simp [highS] <;> omega

def Aspect (x y z w : ℕ) : Prop :=
  (11*y<3*x ∧ 11*w<3*z) ∨ (11*x<3*y ∧ 11*z<3*w)

theorem skew_at (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hc : 5*A+2*G-(4*B+D)≥A-G) (hh : Aspect x y z w) : AtSize A G B D := by
  rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ex : 2*(x/2)+x%2=x := by omega
    obtain ⟨hg,ha,hd,hb⟩ := high_sizes (x/2) y z w (x%2) t
    rw [ex,← hG,← hA] at ha
    rw [ex,← hG] at hg
    rw [← hD,← hB] at hb
    rw [← hD] at hd
    refine ⟨Wide (x/2) y (x%2),Narrow z w,inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    exact high_all (x/2) y z w (x%2) t (by omega) hy hw (by omega) h2 ht
      A G B D (by rw [ex,hA]) (by rw [ex,← hG]) hB hD hc
  · have ew : 2*(w/2)+w%2=w := by omega
    have ez : 2*(w/2)+w%2+z=z+w := by omega
    obtain ⟨hg,ha,hd,hb⟩ := low_sizes (w/2) z y x (w%2) t ht
    rw [Nat.add_comm y x,← hG,← hA] at ha
    rw [Nat.add_comm y x,← hG] at hg
    rw [ez,← hD,← hB] at hb
    rw [ez,← hD] at hd
    refine ⟨Narrow y x,Wide (w/2) z (w%2),inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    exact low_all (w/2) z y x (w%2) t (by omega) hz hx (by omega) h1 ht
      A G B D (by rw [Nat.add_comm y x,hA]) (by rw [Nat.add_comm y x,← hG])
      (by rw [ez,hB]) (by rw [ez,← hD]) hc

def chartCase (A G B D : ℕ) : Prop :=
  let a := A-G
  let c := B-D
  let x := G%a
  let z := D%c
  G/a≠D/c ∨ x=0 ∨ z=0 ∨ Aspect x (a-x) z (c-z)

instance (A G B D : ℕ) : Decidable (chartCase A G B D) := by
  unfold chartCase Aspect
  dsimp only
  infer_instance

theorem chart_dimensions (A G B D : ℕ) (hA : G<A) (hB : D<B)
    (h₃ : 3*(A-G)≤G) (hc : 5*A+2*G-(4*B+D)≥A-G) (hh : chartCase A G B D) :
    AtSize A G B D := by
  let a := A-G
  let c := B-D
  let t := G/a
  let u := D/c
  let x := G%a
  let z := D%c
  have hx : x<a := Nat.mod_lt _ (by unfold a;omega)
  have hz : z<c := Nat.mod_lt _ (by unfold c;omega)
  have ht : 3≤t := (Nat.le_div_iff_mul_le (by unfold a;omega)).mpr h₃
  have ax : x+(a-x)=a := by omega
  have cz : z+(c-z)=c := by omega
  have ha : A=G+(x+(a-x)) := by rw [ax]; unfold a;omega
  have hb : B=D+(z+(c-z)) := by rw [cz]; unfold c;omega
  have hg : G=t*(x+(a-x))+x := by rw [ax,mul_comm];exact (Nat.div_add_mod G a).symm
  have hd : D=u*(z+(c-z))+z := by rw [cz,mul_comm];exact (Nat.div_add_mod D c).symm
  by_cases h : t≠u ∨ x=0 ∨ z=0
  · exact balanced_at _ _ _ _ _ _ _ _ _ _ ha hg hb hd ht hA hc h
  push Not at h
  change t≠u ∨ x=0 ∨ z=0 ∨ Aspect x (a-x) z (c-z) at hh
  have H := (hh.resolve_left (not_not.mpr h.1)).resolve_left h.2.1 |>.resolve_left h.2.2
  rw [← h.1] at hd
  exact skew_at _ _ _ _ _ _ _ _ _ ha hg hb hd ht (by omega) (by omega) (by omega) (by omega) hc H
#print axioms ordered
#print axioms chart_dimensions
end
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- AllPathSizes -/
/- FreeFour -/
/-! Balanced paths in §4. Four unconstrained Kronecker products, using
the Fourier construction in the dense range and elementary embeddings. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {x y w z : ℕ}

def four (U : Fin 4 → Fin x → Fin y → ℂ) (Q : Fin 4 → Fin w → Fin z → ℂ) :
    Matrix (Fin x × Fin w) (Fin y × Fin z) ℂ :=
  fun r p => ∑ k, U k r.1 p.1 * Q k r.2 p.2

def Free (x y w z : ℕ) : Prop :=
  ∃ (U : Fin 4 → Fin x → Fin y → ℂ) (Q : Fin 4 → Fin w → Fin z → ℂ),
    (four U Q).rank = min (y*z) (x*w)

theorem Free.flip (h : Free x y w z) : Free y x z w := by
  obtain ⟨U,Q,h⟩ := h
  refine ⟨fun k i j => U k j i,fun k i j => Q k j i,?_⟩
  change (four U Q).transpose.rank = _
  rw [rank_transpose,h,min_comm]

theorem Free.swap (h : Free x y w z) : Free w z x y := by
  obtain ⟨U,Q,h⟩ := h
  refine ⟨Q,U,?_⟩
  have hh : four Q U = (four U Q).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext r p
    simp [four,mul_comm]
  rw [hh,rank_submatrix,h,mul_comm z,mul_comm w]

theorem supply (f : Fin z → Fin 4 × Fin w) (g : Fin 4 → Fin y → Fin x)
    (hf : Function.Injective f)
    (hg : ∀ i i' : Fin y, ∀ j j' : Fin z,
      g (f j').1 i' = g (f j).1 i → (f j').1=(f j).1 ∧ i'=i) :
    Free x y w z := by
  let U := fun k (h : Fin x) i => if g k i=h then (1:ℂ) else 0
  let Q := fun k (u : Fin w) (j : Fin z) => if k=(f j).1 ∧ u=(f j).2 then (1:ℂ) else 0
  let r := fun p : Fin y × Fin z => (g (f p.2).1 p.1,(f p.2).2)
  have he : (four U Q).submatrix r _root_.id = 1 := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [submatrix_apply,r,id_eq,four,Q]
    rw [Fintype.sum_eq_single (f j').1]
    · simp only [U,one_apply]
      by_cases hl : g (f j').1 i' = g (f j).1 i
      · obtain ⟨hk,rfl⟩ := hg _ _ _ _ hl
        by_cases hu : (f j).2=(f j').2
        · have heq := hf (Prod.ext hk.symm hu)
          subst j';simp
        · have hne : j≠j' := by rintro rfl; contradiction
          simp [hu,hne]
      · have hne : (i,j) ≠ (i',j') := by rintro h; cases h; contradiction
        simp [hl,hne]
    · intro k hk
      simp [hk]
  refine ⟨U,Q,le_antisymm (le_min ?_ ?_) ?_⟩
  · simpa using rank_le_card_width (four U Q)
  · simpa using rank_le_card_height (four U Q)
  have hr := rank_submatrix_le (four U Q) r _root_.id
  rw [he,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
  exact (min_le_left _ _).trans hr

theorem supply_one (hy : y≤x) (hz : z≤w) : Free x y w z := by
  apply supply (fun j => (0,Fin.castLE hz j)) (fun _ i => Fin.castLE hy i)
  · intro j j' h
    exact Fin.ext (congrArg (fun p : Fin 4 × Fin w => p.2.val) h)
  · intro i i' _ _ h
    exact ⟨rfl,Fin.ext (congrArg (@Fin.val x) h)⟩

theorem supply_four (hy : 4*y≤x) (hz : z≤4*w) : Free x y w z := by
  apply supply (fun j => finProdFinEquiv.symm (Fin.castLE hz j))
    (fun k i => Fin.castLE hy (finProdFinEquiv (k,i)))
  · intro j j' h
    exact Fin.ext (congrArg (@Fin.val (4*w)) (finProdFinEquiv.symm.injective h))
  · intro i i' j j' h
    have e := finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val x) h) :
      finProdFinEquiv ((finProdFinEquiv.symm (Fin.castLE hz j') : Fin 4 × Fin w).1,i') =
      finProdFinEquiv ((finProdFinEquiv.symm (Fin.castLE hz j) : Fin 4 × Fin w).1,i))
    exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

theorem fourier_four (hx : y≤x) (hw : w≤z) (hy : 0<y) (hp : 0<w)
    (hu : x≤3*y ∨ z≤3*w) : Free x y w z := by
  have h : realized z x y w 3 (min (y*z) (x*w)) := by
    apply full_rank hy hx hp hw
    rcases le_total (y*z) (x*w) with hl|hl
    · have hz : z≤3*w := by
        rcases hu with h|h
        · nlinarith
        · exact h
      left; exact ⟨hl,by omega⟩
    · have he : x≤3*y := by
        rcases hu with h|h
        · exact h
        · nlinarith
      right; exact ⟨hl,by omega⟩
  obtain ⟨l,m,v,E,H,_,_,_,_,_,_,_,_,hr⟩ := h
  refine ⟨fun k i j => l i ^ (E j).val * l i ^ k.val,
    fun k i j => m j ^ (H i).val * v j k.val,?_⟩
  rw [← hr]
  apply congrArg Matrix.rank
  ext r p
  simp only [four,K,poly,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => l r.1 ^ (E p.1).val * l r.1 ^ k * (m p.2 ^ (H r.2).val * v p.2 k)) 4]
  apply sum_congr rfl
  intro k _
  ring
#print axioms supply_four
#print axioms fourier_four
end
end ResearchVerification.Friedland.RectH2.Chain

/- FourReflect -/
/-! Castling with four products, §2(b). The kernel maps into the smaller
reflected kernel after applying the stacked right factor. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500
variable {x y w z d e : ℕ}

def col (k : Fin 4) (i : Fin y) : Fin (4*y) := finProdFinEquiv (k,i)

def primal (M : Matrix (Fin x) (Fin (4*y)) ℂ) (R : Matrix (Fin (4*w)) (Fin z) ℂ) :=
  four (fun k h i => M h (col k i)) (fun k f j => R (col k f) j)

def reflected (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ) :=
  four (fun k i a => U (col k i) a) (fun k b f => Q b (col k f))

def expandR (y : ℕ) (R : Matrix (Fin (4*w)) (Fin z) ℂ) :
    (Fin y × Fin z → ℂ) →ₗ[ℂ] (Fin (4*y) × Fin w → ℂ) where
  toFun X r := (R *ᵥ fun j => X ((finProdFinEquiv.symm r.1 : Fin 4 × Fin y).2,j))
      (col (finProdFinEquiv.symm r.1 : Fin 4 × Fin y).1 r.2)
  map_add' X Y := by funext r; simp [mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    funext r
    simp [mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

theorem expand_apply (R : Matrix (Fin (4*w)) (Fin z) ℂ) (X : Fin y × Fin z → ℂ)
    (k : Fin 4) (i : Fin y) (f : Fin w) :
    expandR y R X (col k i,f)=(R *ᵥ fun j => X (i,j)) (col k f) := by
  simp only [expandR,col,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem expand_inj (R : Matrix (Fin (4*w)) (Fin z) ℂ) (hr : R.rank=z) :
    Function.Injective (expandR y R) := by
  intro X Y h
  funext ⟨i,j⟩
  have hi := full_inj R (by simpa using hr)
  have he : R.mulVecLin (fun j => X (i,j))=R.mulVecLin (fun j => Y (i,j)) := by
    funext p
    obtain ⟨⟨k,f⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin w ≃ _).surjective p
    rw [mulVecLin_apply,mulVecLin_apply]
    exact (expand_apply R X k i f).symm.trans ((congrFun h (col k i,f)).trans (expand_apply R Y k i f))
  exact congrFun (hi he) j

theorem primal_act (M : Matrix (Fin x) (Fin (4*y)) ℂ) (R : Matrix (Fin (4*w)) (Fin z) ℂ)
    (X : Fin y × Fin z → ℂ) (h : Fin x) (f : Fin w) :
    (primal M R *ᵥ X) (h,f) = (M *ᵥ fun a => expandR y R X (a,f)) h := by
  conv => rhs; unfold mulVec dotProduct; rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin y ≃ _)]
  simp only [primal,four,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul]
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  rw [show finProdFinEquiv (k,i) = col k i from rfl,expand_apply]
  simp only [mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem reflect_act (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ)
    (Z : Fin d × Fin w → ℂ) (i : Fin y) (b : Fin e) :
    (reflected U Q *ᵥ Z) (i,b) =
      (Q *ᵥ fun a => up U Z (col (finProdFinEquiv.symm a : Fin 4 × Fin w).1 i,
        (finProdFinEquiv.symm a : Fin 4 × Fin w).2)) b := by
  conv => rhs; unfold mulVec dotProduct; rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin w ≃ _)]
  simp only [reflected,four,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,
    Equiv.symm_apply_apply,up,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  rw [sum_comm]
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro a _
  unfold col
  ring

theorem castling (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ)
    (hu : U.rank=d) (hq : Q.rank=e)
    (hd : d+x=4*y) (he : e+z=4*w)
    (hk : (reflected U Q).rank=min (d*w) (y*e)) : Free x y w z := by
  obtain ⟨M,_,hm⟩ := exact_left U hu hd
  obtain ⟨R,hr,hrq⟩ := exact_right Q hq he
  let P := primal M R
  let S := reflected U Q
  have him : (ker P.mulVecLin).map (expandR y R) ≤ (ker S.mulVecLin).map (up U) := by
    rintro _ ⟨X,hX,rfl⟩
    change P *ᵥ X = 0 at hX
    have hl (f : Fin w) : (fun a => expandR y R X (a,f)) ∈ LinearMap.range U.mulVecLin := by
      rw [← hm,mem_ker,mulVecLin_apply]
      funext h
      rw [← primal_act];exact congrFun hX (h,f)
    choose Z hZ using hl
    let Y := fun p : Fin d × Fin w => Z p.2 p.1
    have hy : up U Y=expandR y R X := by
      funext r
      exact congrFun (hZ r.2) r.1
    refine ⟨Y,?_,hy⟩
    change S *ᵥ Y = 0
    funext ⟨i,b⟩
    unfold S
    rw [reflect_act,hy]
    have hh : R.mulVecLin (fun j => X (i,j)) ∈ ker Q.mulVecLin := by
      rw [← hrq]
      exact ⟨_,rfl⟩
    have hval :
        (fun a : Fin (4*w) => expandR y R X (col (finProdFinEquiv.symm a : Fin 4 × Fin w).1 i,
          (finProdFinEquiv.symm a : Fin 4 × Fin w).2)) = R.mulVecLin (fun j => X (i,j)) := by
      funext p
      obtain ⟨⟨k,f⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin w ≃ _).surjective p
      simp only [Equiv.symm_apply_apply,expand_apply,mulVecLin_apply]
      rfl
    rw [hval]
    exact congrFun (mem_ker.mp hh) b
  have hb := Submodule.finrank_mono him
  rw [map_dim _ (expand_inj R hr)] at hb
  have hl : finrank ℂ (ker P.mulVecLin) ≤ finrank ℂ (ker S.mulVecLin) :=
    hb.trans (Submodule.finrank_map_le _ _)
  have h₁ := finrank_range_add_finrank_ker P.mulVecLin
  have h₂ := finrank_range_add_finrank_ker S.mulVecLin
  simp only [← rank_range,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  have hp := rank_le_card_height P
  simp only [Fintype.card_prod,Fintype.card_fin] at hp
  have heq : y*z+y*e=x*w+d*w := by
    rw [← mul_add,← add_mul,add_comm z,add_comm x,hd,he];ring
  change S.rank = _ at hk
  refine ⟨fun k h i => M h (col k i),fun k f j => R (col k f) j,?_⟩
  change P.rank = _
  omega

#print axioms castling
end
end ResearchVerification.Friedland.RectH2.Chain

/- AllFour -/
/-! Balanced paths in §4. Four unconstrained Kronecker products, using
the Fourier construction in the dense range and elementary embeddings. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {x y w z : ℕ}

theorem reflect_four {a b : ℕ} (ha : y+a=4*x) (hb : w+b=4*z)
    (hx : y≤x) (hw : w≤z) (hy : 0<y) (hp : 0<w)
    (hu : x≤3*y ∨ z≤3*w) : Free a x z b := by
  have h : realized z x y w 3 (min (y*z) (x*w)) := by
    apply full_rank hy hx hp hw
    rcases le_total (y*z) (x*w) with hl|hl
    · have hz : z≤3*w := by
        rcases hu with h|h
        · nlinarith
        · exact h
      left; exact ⟨hl,by omega⟩
    · have he : x≤3*y := by
        rcases hu with h|h
        · exact h
        · nlinarith
      right; exact ⟨hl,by omega⟩
  obtain ⟨l,m,v,E,H,_,_,_,_,hv,_,hl,hm,hr⟩ := h
  let U : Matrix (Fin (4*x)) (Fin y) ℂ := fun r j =>
    let p : Fin 4 × Fin x := finProdFinEquiv.symm r
    l p.2 ^ (E j).val * l p.2 ^ p.1.val
  let Q : Matrix (Fin w) (Fin (4*z)) ℂ := fun i r =>
    let p : Fin 4 × Fin z := finProdFinEquiv.symm r
    m p.2 ^ (H i).val * v p.2 p.1.val
  have hU : U.rank=y := by
    have h0 : U.submatrix (col 0 : Fin x → _) _root_.id =
        Matrix.of (fun i j => l i ^ (E j).val) := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp only [id_eq,U,col,Equiv.symm_apply_apply,Fin.val_zero,pow_zero,mul_one,of_apply]
    have hh := rank_submatrix_le U (col 0 : Fin x → _) _root_.id
    rw [h0,hl] at hh
    exact le_antisymm (by simpa using rank_le_card_width U) hh
  have hQ : Q.rank=w := by
    have h3 : Q.submatrix _root_.id (col 3 : Fin z → _) =
        (Matrix.of (fun j i => m j ^ (H i).val)).transpose := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp only [id_eq,Q,col,Equiv.symm_apply_apply,
        show (3 : Fin 4).val=3 from rfl,hv,mul_one,transpose_apply,of_apply]
    have hh := rank_submatrix_le Q _root_.id (col 3 : Fin z → _)
    rw [h3,rank_transpose,hm] at hh
    exact le_antisymm (by simpa using rank_le_card_height Q) hh
  apply castling U Q hU hQ ha hb
  rw [← hr]
  apply congrArg Matrix.rank
  ext r p
  simp only [reflected,four,U,Q,col,Equiv.symm_apply_apply,K,poly,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => l r.1 ^ (E p.1).val * l r.1 ^ k * (m p.2 ^ (H r.2).val * v p.2 k)) 4]
  apply sum_congr rfl
  intro k _
  ring

theorem increasing (hy : 0<y) (hw : 0<w) (hl : y≤x) (hr : w≤z)
    (h : ¬ (11*y<3*x ∧ 11*w<3*z)) : Free x y w z := by
  by_cases hb : x≤3*y ∨ z≤3*w
  · exact fourier_four hl hr hy hw hb
  by_cases hu : 4*y≤x
  · exact supply_four hu (by omega)
  by_cases hv : 4*w≤z
  · exact (supply_four hv (show x≤4*y by omega)).swap.flip
  exact reflect_four (y:=4*y-x) (w:=4*w-z) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem balanced_four (hx : 0<x) (hy : 0<y) (hw : 0<w) (hz : 0<z)
    (h : ¬ Aspect x y z w) : Free x y w z := by
  unfold Aspect at h
  rcases le_total y x with h₁|h₁ <;> rcases le_total w z with h₂|h₂
  · exact increasing hy hw h₁ h₂ (fun he => h (.inl he))
  · exact supply_one h₁ h₂
  · exact (supply_one h₁ h₂).flip
  · exact (increasing hx hz h₁ h₂ (fun he => h (.inr he))).flip
#print axioms reflect_four
#print axioms balanced_four
end
end ResearchVerification.Friedland.RectH2.Chain

/- BalancedChart -/
/-! Put the free tensor into the *actual* balanced secondary table.
The four slots are available even at the endpoint t=3. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500
variable {x y w z t : ℕ}

def cf (u : Fin 4 → ℂ) (j : ℕ) : ℂ := if h : j<4 then u ⟨j,h⟩ else 0

def vf (t : ℕ) (v : Fin 4 → ℂ) (j : ℕ) : ℂ := if j≤t then cf v (t-j) else 0

theorem place_four (ht : 3≤t) (u v : Fin 4 → ℂ) :
    anti t (cf u) (vf t v)=∑ k,u k*v k := by
  unfold anti
  have hs : Finset.range 4 ⊆ Finset.range (t+1) := range_mono (by omega)
  rw [← Finset.sum_subset hs (f:=fun i => cf u i * vf t v (t-i)) (by
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [cf,hi])]
  rw [← Fin.sum_univ_eq_sum_range (fun i => cf u i * vf t v (t-i)) 4]
  apply sum_congr rfl
  intro k _
  have he : t-(t-k.val)=k.val := by omega
  simp [vf,he,cf]

def leftFour (U : Fin 4 → Fin x → Fin y → ℂ) :
    Narrow x y → Narrow x y → ℕ → ℂ
  | .inr i, .inl h => cf (fun k => U k h i)
  | _,_ => 0

def rightFour (t : ℕ) (Q : Fin 4 → Fin w → Fin z → ℂ) :
    Narrow z w → Narrow z w → ℕ → ℂ
  | .inl j, .inr f => vf t (fun k => Q k f j)
  | _,_ => 0

def getFour (t : ℕ) (r : Fin x × Fin w) :
    Gets (highS x y t) (highS z w t) :=
  ⟨.inl r.1,.inr r.2,0,by simp [highS]⟩

def giveFour (t : ℕ) (p : Fin y × Fin z) :
    Gives (highS x y t) (highS z w t) t :=
  ⟨(.inr p.1,.inl p.2),rfl,rfl⟩

theorem free_table (ht : 3≤t) (h : Free x y w z) :
    GoodTable (highS x y t) (highS z w t) t := by
  obtain ⟨U,Q,hr⟩ := h
  have hv : ∀ i j a, highS z w t j<a → rightFour t Q i j a=0 := by
    rintro (i|i) (j|j) a ha <;> simp [highS] at ha <;> simp [rightFour,vf,not_le.mpr ha]
  let A := antiTable (highS x y t) (highS z w t) t (leftFour U) (rightFour t Q)
  have hh : A.submatrix (getFour t) (giveFour t) = four U Q := by
    ext r p
    rw [Matrix.submatrix_apply]
    change anti t (cf (fun k => U k r.1 p.1)) (vf t (fun k => Q k r.2 p.2)) = _
    exact place_four ht _ _
  have h₀ := Matrix.rank_submatrix_le A (getFour t) (giveFour t)
  rw [hh,hr] at h₀
  refine ⟨leftFour U,rightFour t Q,hv,le_antisymm (table_upper _ _ _ _ _ hv) ?_⟩
  have hk : (∑ a : Narrow x y,∑ i : Narrow z w,(highS z w t i-highS x y t a))=y*z := by
    simp [Fintype.sum_sum_type,highS,Narrow]
  have hc : (∑ a : Narrow x y,∑ i : Narrow z w,(highS x y t a-highS z w t i))=x*w := by
    simp [Fintype.sum_sum_type,highS,Narrow]
  rw [hk,hc]
  exact h₀

theorem balanced_positive (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hc : 5*A+2*G-(4*B+D)≥A-G) : AtSize A G B D := by
  by_cases H : Aspect x y z w
  · exact skew_at _ _ _ _ _ _ _ _ _ hA hG hB hD ht hx hy hz hw hc H
  have h := free_table ht (balanced_four hx hy hw hz H)
  obtain ⟨hg,ha⟩ := even_sizes x y t
  obtain ⟨hd,hb⟩ := even_sizes z w t
  rw [← hG] at hg ha
  rw [← hD] at hd hb
  rw [← hA] at ha
  rw [← hB] at hb
  refine ⟨Narrow x y,Narrow z w,inferInstance,inferInstance,inferInstance,inferInstance,
    highS x y t,highS z w t,t,ha,hg,hb,hd,?_⟩
  refine h.all_shared ?_ A G B D ha hg hb hd hc (by omega)
  rintro (a|a) <;> simp [highS] <;> omega

theorem all_dimensions (A G B D : ℕ) (hA : G<A) (hB : D<B)
    (h₃ : 3*(A-G)≤G) (hc : 5*A+2*G-(4*B+D)≥A-G) :
    AtSize A G B D := by
  let a := A-G
  let c := B-D
  let t := G/a
  let u := D/c
  let x := G%a
  let z := D%c
  have hx : x<a := Nat.mod_lt _ (by unfold a;omega)
  have hz : z<c := Nat.mod_lt _ (by unfold c;omega)
  have ht : 3≤t := (Nat.le_div_iff_mul_le (by unfold a;omega)).mpr h₃
  have ax : x+(a-x)=a := by omega
  have cz : z+(c-z)=c := by omega
  have ha : A=G+(x+(a-x)) := by rw [ax]; unfold a;omega
  have hb : B=D+(z+(c-z)) := by rw [cz]; unfold c;omega
  have hg : G=t*(x+(a-x))+x := by rw [ax,mul_comm];exact (Nat.div_add_mod G a).symm
  have hd : D=u*(z+(c-z))+z := by rw [cz,mul_comm];exact (Nat.div_add_mod D c).symm
  by_cases h : t≠u ∨ x=0 ∨ z=0
  · exact balanced_at _ _ _ _ _ _ _ _ _ _ ha hg hb hd ht hA hc h
  push Not at h
  rw [← h.1] at hd
  exact balanced_positive _ _ _ _ _ _ _ _ _ ha hg hb hd ht (by omega) (by omega) (by omega) (by omega) hc

#print axioms free_table
#print axioms all_dimensions
end
end ResearchVerification.Friedland.RectH2.Chain

/- ChartStrip -/
namespace ResearchVerification.Friedland.RectH2.Chain
open LocalParameters PartialTangent DenseSupportWitness FourierPoles
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def LocalSize (b T q p : ℕ) : Prop :=
  AtSize (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat

theorem unbalanced_local {b T q p : ℕ} (h : NarrowChart b T q p) (hu : Unbalanced T p) :
    LocalSize b T q p := by
  have hG := h.positive_G
  have ha := h.positive_a0
  have ht := h.three_a0
  have hf := h.free_labels
  unfold a0 at ha ht hf
  obtain ⟨hq,_,hp,_,_⟩ := signed_identities b T q p
  have hd := hu.2.2.1
  have hb := hu.2.2.2
  unfold LocalSize
  apply all_dimensions <;> omega

/-- This is precisely where the diagonal repair and the final lift are needed.
Do not use this proposition as a theorem without proving it. -/
def LiftRemaining : Prop := ∀ b T q p : ℕ, NarrowChart b T q p → Unbalanced T p →
  ¬ localTest b T q p → LocalSize b T q p → Witness b T q p

theorem apply_local (lift : LiftRemaining) {b T q p : ℕ} (h : NarrowChart b T q p) :
    Witness b T q p := by
  by_cases ht : localTest b T q p
  · exact partial_block b T q p h ht
  rcases classify h with hd|he|hl|hu
  · exact dense_gate b T q p h hd
  · exact UnequalFloorWitness.unequal_gate b T q p h he
  · exact aligned_gate b T q p h hl
  exact lift b T q p h hu ht (unbalanced_local h hu)

theorem strip_of_lift (lift : LiftRemaining) (b c : ℕ) (hb : 5≤b) (hs : b<c)
    (hc : c<2*(b-1)) (hl : 26*b<15*expected b c) (hr : 4*expected b c<7*b) :
    BoundedWitness b c (expected b c) := by
  obtain ⟨T₁,T₂,p₁,p₂,hT,hp,_,_,_,_,_,_,h₁,h₂⟩ :=
    NarrowStrip.split b c hb hs hc hl hr
  have l := apply_local lift h₁
  have r := apply_local lift h₂
  rw [← hp] at l r
  have h := SupportedGluing.two_blocks l r
  rw [hT,hp] at h
  exact bounded_of_complex h

/-- The second local format in §6, evaluated at actual widths. -/
def secondSize (b c : ℕ) : Prop :=
  let r := expected b c
  LocalSize b (c-b-1) r (2*r-3*b)

theorem examples_second :
    secondSize 19 27 ∧ secondSize 121 167 ∧ secondSize 91 126 ∧
    secondSize 214 294 ∧ secondSize 243 335 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply all_dimensions <;> decide +kernel
#print axioms unbalanced_local
#print axioms strip_of_lift
#print axioms examples_second
end ResearchVerification.Friedland.RectH2.Chain
end

section
/- AfterLift -/
namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2
open ResearchVerification.Friedland.RectH2.Chain
open ResearchVerification.Friedland.RectH2.FourierPoles
open ResearchVerification.Friedland.SquareH2.Additional

/-- The remaining floor-zero region, after applying §6. -/
def LowerStrip : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
  let r := expected b c
  5*b<3*r → 15*r≤26*b → 3*r<4*c → 5*c<4*r →
  r < (7*b-4*r)*(4*c-3*r) → ¬ Reversed b c r → BoundedWitness b c r

theorem lower_iff (lift : LiftRemaining) : OutsideSplit ↔ LowerStrip := by
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆
    refine H b c hb hs hc h₁ ?_ h₃ h₄ h₅ h₆ ?_
    · change 4*r<7*b
      omega
    intro h
    exact (not_lt.mpr h₂) h.1
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆ _
    rcases lt_or_ge (26*b) (15*r) with h|h
    · exact strip_of_lift lift b c hb (by omega) hc h h₂
    exact H b c hb hs hc h₁ h h₃ h₄ h₅ h₆

/-- Single entry for the two exact parents. Only the conditional improvement
of the floor-zero part uses LiftRemaining. For the unconditional equivalence
without the new restriction, use snapshot61. -/
theorem after_lift (lift : LiftRemaining) :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
     OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2) ↔
    (small40 ∧ highTarget) ∧
     LowerStrip ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  snapshot61.trans (and_congr Iff.rfl (and_congr (lower_iff lift) Iff.rfl))

#print axioms snapshot61
#print axioms after_lift
end FriedlandIntegration
end
