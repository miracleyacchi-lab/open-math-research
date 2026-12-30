import FAV24LimitKernel2039
import FAV24PacketRates2039
import FAV24Cancel2039

open RectangularH3 Matrix Filter Topology
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P] [DecidableEq H]

def packetSlope2039 (G : ℕ) (group : Fin r → H) (center : H → ℂ)
    (β : Fin r → ℕ) (t : ℂ) (j : Fin r) : ℂ :=
  center (group j)+t^(G+β j)

def packetVel2039 (G : ℕ) (α : Fin r → ℕ) (v : Fin r → Fin a → ℂ)
    (t : ℂ) (j : Fin r) (i : Fin a) : ℂ :=
  t^(G+α j)*v j i

def packetLeadRow2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (group : Fin r → H)
    (α β : Fin r → ℕ) (A B : P → ℕ) (v : Fin r → Fin a → ℂ)
    (i : Fin a) (q : Q) (p : P) : ℂ :=
  if l q=u q ∨ i=owner (l q) ∨ i=next (owner (l q)) then 0
  else if group (l q)=group (u q) then
    (0:ℂ)^(B p+min (α (l q)) (α (u q))-(A p+min (β (l q)) (β (u q)))) *
      (normDiff (α (l q)) (α (u q)) (v (l q) i) (v (u q) i) 0 /
       normDiff (β (l q)) (β (u q)) 1 1 0)
  else 0

def packetLead2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (group : Fin r → H)
    (α β : Fin r → ℕ) (A B : P → ℕ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (W : Matrix Q P ℂ) :
    Matrix (TensorIndex a b c) P ℂ := fun i p =>
    ∑ q, packetLeadRow2039 owner next l u group α β A B v i.1 q p *
      y (l q) i.2.1 * z (u q) i.2.2 * W q p

omit [Fintype Q] [Fintype P] in
lemma packetSlopePair2039 (G : ℕ) (hG : 0<G) (group : Fin r → H)
    (center : H → ℂ) (inj : Function.Injective center) (β : Fin r → ℕ)
    (l u : Q → Fin r)
    (bd : ∀ q, l q≠u q → group (l q)=group (u q) → β (l q)≠β (u q))
    (q : Q) (hn : l q≠u q) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), packetSlope2039 G group center β t (l q)≠
      packetSlope2039 G group center β t (u q) := by
  by_cases hg : group (l q)=group (u q)
  · filter_upwards [same_group_slopes_separate2039 G _ _ (bd q hn hg)] with t h
    simpa [packetSlope2039,hg] using h
  · exact cross_group_slopes_separate2039 hG _ _ _ _
      (fun h=>hg (inj h))

omit [Fintype P] in
/-- Whole-column support and exponent conditions yield the actual coefficient
matrix, not merely a freely chosen projected matrix. -/
theorem packetLeading2039 (G : ℕ) (hG : 0<G)
    (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (group : Fin r → H)
    (center : H → ℂ) (inj : Function.Injective center)
    (α β : Fin r → ℕ) (A B : P → ℕ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (W : Matrix Q P ℂ)
    (bd : ∀ q, l q≠u q → group (l q)=group (u q) → β (l q)≠β (u q))
    (sameOrder : ∀ q p, W q p≠0 → group (l q)=group (u q) →
       A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀ q p, W q p≠0 → group (l q)≠group (u q) →
       A p<B p+G+min (α (l q)) (α (u q))) :
    ∀ p, Tendsto (fun t i=> (t^(B p)/t^(A p)) *
       (div1 owner next l u (packetSlope2039 G group center β t)
         (packetVel2039 G α v t) y z * W) i p)
       (𝓝[≠] (0:ℂ)) (𝓝 (fun i=>packetLead2039 owner next l u group α β A B v y z W i p)) := by
  classical
  intro p
  apply tendsto_pi_nhds.mpr
  intro i
  rcases i with ⟨i,j,k⟩
  have term (q : Q) :
      Tendsto (fun t:ℂ=>(t^(B p)/t^(A p)) *
        div1 owner next l u (packetSlope2039 G group center β t)
          (packetVel2039 G α v t) y z (i,j,k) q * W q p)
        (𝓝[≠] (0:ℂ))
        (𝓝 (packetLeadRow2039 owner next l u group α β A B v i q p *
             y (l q) j*z (u q) k*W q p)) := by
    by_cases hw : W q p=0
    · simp [hw]
    by_cases hm : l q=u q ∨ i=owner (l q) ∨ i=next (owner (l q))
    · simp [div1,packetLeadRow2039,hm]
    have hn : l q≠u q := fun h=>hm (.inl h)
    by_cases hg : group (l q)=group (u q)
    · have lim := same_group_ratio_limit2039 G (α (l q)) (α (u q))
          (β (l q)) (β (u q)) (A p) (B p) (v (l q) i) (v (u q) i)
          (bd q hn hg) (sameOrder q p hw hg)
      have lim' := ((lim.mul_const (y (l q) j)).mul_const (z (u q) k)).mul_const (W q p)
      simp only [packetLeadRow2039,if_neg hm,if_pos hg]
      apply (show Tendsto _ _ _ from lim').congr'
      exact Eventually.of_forall (fun t=>by
        have eq : packetSlope2039 G group center β t (l q)-
            packetSlope2039 G group center β t (u q)=
            t^(G+β (l q))-t^(G+β (u q)) := by simp [packetSlope2039,hg]
        simp [div1,hm,packetVel2039,eq,mul_assoc])
    · have lim := cross_group_ratio_limit2039 hG (α (l q)) (α (u q))
          (β (l q)) (β (u q)) (A p) (B p) (v (l q) i) (v (u q) i)
          _ _ (fun h=>hg (inj h)) (crossOrder q p hw hg)
      have lim' := ((lim.mul_const (y (l q) j)).mul_const (z (u q) k)).mul_const (W q p)
      simp only [packetLeadRow2039,if_neg hm,if_neg hg]
      apply (show Tendsto _ _ _ from lim').congr'
      exact Eventually.of_forall (fun t=>by
        have eq : packetSlope2039 G group center β t (l q)-
            packetSlope2039 G group center β t (u q)=
            crossDen G (β (l q)) (β (u q)) (center (group (l q))) (center (group (u q))) t := by
          unfold packetSlope2039 crossDen
          ring
        simp [div1,hm,packetVel2039,eq,mul_assoc])
  have lim := tendsto_finsetSum Finset.univ (fun q _=>term q)
  apply (show Tendsto _ _ _ from lim).congr'
  exact Eventually.of_forall (fun t=>by
    dsimp only
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring)

#print axioms packetLeading2039
end
end RectangularH3.FA2039S
