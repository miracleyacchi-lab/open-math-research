import ThirdPole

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
