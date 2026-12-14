import PartialChart

/-! Arithmetic and geometric cases for a partial block with shared labels.
Equal floors only need a rank witness in the strict residual region. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

theorem common_budget (d a g B D b T q p : ℕ)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hs:0≤ slack b T q p) : a*D ≤ g*B+p := by
  have hi:q*T+p*b+a*D=3*b*T+g*B := by rw [hq,hb,hp,hT];ring
  have he:3*b*T≤q*T+p*(b+1) := by
    unfold slack at hs
    exact_mod_cast sub_nonneg.mp hs
  nlinarith only [hi,he]

/-- For d=0 the aligned single product is already available. -/
def Need (d a g B D q p : ℕ) : Prop :=
  0<a → 0<g → 0<B → 0<D → p<a*D → a*D≤g*B+p →
    (0<d ∨ a<g ∨ D<B) → Chart d a g B D q p

theorem common_block (d a g B D b T q p : ℕ) (hg:0<g) (hD:0<D)
    (hpq:p≤q)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hs:0≤ slack b T q p) (hr:Need d a g B D q p) : Witness b T q p := by
  by_cases h₀:a=0 ∨ B=0
  · exact equal_floor_zero_witness d a g B D b T q p hpq hq hb hp hT h₀ hs
  rcases le_or_gt (a*D) p with h|h
  · exact balanced_capacity d a g B D b T q p hpq hq hb hp hT h
  have cap:= common_budget d a g B D b T q p hq hb hp hT hs
  by_cases hn:0<d ∨ a<g ∨ D<B
  · exact partial_lift d a g B D b T q p hq hb hp hT
      (hr (by omega) hg (by omega) hD h cap hn)
  have hd:d=0:=by omega
  subst d
  simp only [zero_add,one_mul,zero_mul,add_zero] at hq hb hp hT
  exact binary_aligned_witness a g B D b T q p (by omega) (by omega) hpq
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The three possible unequal-floor comparisons in the paper. -/
def Order (d e B D : ℕ) : Prop :=
  d≤e ∨ (e<d ∧ d≤4*e) ∨ (d=1 ∧ e=0 ∧ D≤B)
theorem block (d e a g B D b T q p : ℕ) (hg:0<g) (hD:0<D)
    (hpq:p≤q)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((e+1)*B+e*D)+(B+D))
    (hT:T=2*((e+1)*B+e*D)+(B+D))
    (hs:0≤ slack b T q p) (ho:Order d e B D)
    (hr:d=e → Need d a g B D q p) : Witness b T q p := by
  by_cases he:d=e
  · subst e
    exact common_block d a g B D b T q p hg hD hpq hq hb hp hT hs (hr rfl)
  rcases ho with h|h|⟨rfl,rfl,h⟩
  · exact balanced_floor_witness d e a g B D b T q p hpq hq hb hp hT
      (Or.inl (by omega)) hs
  · exact balanced_floor_witness d e a g B D b T q p hpq hq hb hp hT (Or.inr h) hs
  · simp only [zero_mul,one_mul,zero_add,add_zero] at hq hb hp hT
    exact partial_one_zero a g B D b T q p hpq h (by omega) (by omega) hp hT hs
#print axioms common_budget
#print axioms common_block
#print axioms block
end ResearchVerification.Friedland.RectH2.CommonFloor
