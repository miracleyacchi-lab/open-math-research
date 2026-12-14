import SharedComplete
import PositiveSplit
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1

/- The three block statements cover different floor comparisons and
capacity regimes. The last statement glues partial tangent decompositions
and returns the grid bound for the original tensor. -/
def H1 : Prop :=
  ∀ u k R J b T q p:ℕ, 0<k → 0<J → p≤q →
    q=3*u+2*k → b=2*u+k → p=3*R+J → T=2*R+J →
    0≤ (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let d:=u/k
    let e:=R/J
    let a:=u%k
    let g:=k-a
    let B:=R%J
    let D:=J-B
    (d≤e ∨ (e<d ∧ d≤4*e) ∨ (d=1 ∧ e=0 ∧ D≤B)) →
    4*g≤3*a → a≤q-p →
    d≠e →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H2 : Prop :=
  ∀ u k R J b T q p:ℕ, 0<k → 0<J → p≤q →
    q=3*u+2*k → b=2*u+k → p=3*R+J → T=2*R+J →
    0≤ (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let d:=u/k
    let e:=R/J
    let a:=u%k
    let g:=k-a
    let B:=R%J
    let D:=J-B
    (d≤e ∨ (e<d ∧ d≤4*e) ∨ (d=1 ∧ e=0 ∧ D≤B)) →
    4*g≤3*a → a≤q-p →
    d=e → ¬(0<a ∧ 0<B ∧ p<a*D ∧ (0<d ∨ a<g ∨ D<B)) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H3 : Prop :=
  ∀ u k R J b T q p:ℕ, 0<k → 0<J → p≤q →
    q=3*u+2*k → b=2*u+k → p=3*R+J → T=2*R+J →
    0≤ (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let d:=u/k
    let e:=R/J
    let a:=u%k
    let g:=k-a
    let B:=R%J
    let D:=J-B
    (d≤e ∨ (e<d ∧ d≤4*e) ∨ (d=1 ∧ e=0 ∧ D≤B)) →
    4*g≤3*a → a≤q-p →
    d=e → (0<a ∧ 0<B ∧ p<a*D ∧ (0<d ∨ a<g ∨ D<B)) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H4 : Prop :=
  (∀ u k R J b T q p:ℕ, 0<k → 0<J → p≤q →
    q=3*u+2*k → b=2*u+k → p=3*R+J → T=2*R+J →
    0≤ (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let d:=u/k
    let e:=R/J
    let a:=u%k
    let g:=k-a
    let B:=R%J
    let D:=J-B
    (d≤e ∨ (e<d ∧ d≤4*e) ∨ (d=1 ∧ e=0 ∧ D≤B)) →
    4*g≤3*a → a≤q-p →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))) →
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    4*(k-u%k) ≤ 3*(u%k) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro unequal small repair glue
  apply glue
  intro u k R J b T q p hk hj hpq hq hb hp hT hs d e a g B D ho hc hx
  by_cases he:d=e
  · by_cases hr:0<a ∧ 0<B ∧ p<a*D ∧ (0<d ∨ a<g ∨ D<B)
    · exact repair u k R J b T q p hk hj hpq hq hb hp hT hs ho hc hx he hr
    · exact small u k R J b T q p hk hj hpq hq hb hp hT hs ho hc hx he hr
  · exact unequal u k R J b T q p hk hj hpq hq hb hp hT hs ho hc hx he

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity FourierPoles Chain
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

theorem owner_formula {I J:Type} : (leftOwner : I ⊕ J→Bool)=
    Sum.elim (fun _ => true) (fun _ => false):=by
  funext i
  cases i <;> rfl

theorem blocks_unequal : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro u k R J b T q p hk hj hpq hq hb hp hT hs d e a g B D ho hc hx he
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hj
  have hg:0<g:=Nat.sub_pos_of_lt (Nat.mod_lt u hk)
  have hD:0<D:=Nat.sub_pos_of_lt (Nat.mod_lt R hj)
  have hq':q=3*((d+1)*a+d*g)+2*(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hq
  have hb':b=2*((d+1)*a+d*g)+(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hb
  have hp':p=3*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hp
  have hT':T=2*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hT
  change Spans (I:=Fin 3) (J:=Fin b) (K:=Fin T) (R:=Fin p ⊕ Fin (q-p))
    (Sum.elim (fun _ => true) (fun _ => false))
  rw [← owner_formula]
  change Witness b T q p
  rcases ho with h|h|⟨h₁,h₂,h⟩
  · exact balanced_floor_witness d e a g B D b T q p hpq hq' hb' hp' hT'
      (Or.inl (lt_of_le_of_ne h he)) hs
  · exact balanced_floor_witness d e a g B D b T q p hpq hq' hb' hp' hT' (Or.inr h) hs
  · rw [h₁] at hq' hb'
    rw [h₂] at hp' hT'
    simp only [zero_mul,one_mul,zero_add,add_zero] at hq' hb' hp' hT'
    exact partial_one_zero a g B D b T q p hpq h (by omega) (by omega) hp' hT' hs
theorem blocks_aligned : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro u k R J b T q p hk hj hpq hq hb hp hT hs d e a g B D ho hc hx he small
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hj
  have hg:0<g:=Nat.sub_pos_of_lt (Nat.mod_lt u hk)
  have hD:0<D:=Nat.sub_pos_of_lt (Nat.mod_lt R hj)
  have hq':q=3*((d+1)*a+d*g)+2*(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hq
  have hb':b=2*((d+1)*a+d*g)+(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hb
  have hp':p=3*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hp
  have hT':T=2*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hT
  change Spans (I:=Fin 3) (J:=Fin b) (K:=Fin T) (R:=Fin p ⊕ Fin (q-p))
    (Sum.elim (fun _ => true) (fun _ => false))
  rw [← owner_formula]
  change Witness b T q p
  rw [← he] at hp' hT'
  by_cases h₀:a=0 ∨ B=0
  · exact equal_floor_zero_witness d a g B D b T q p hpq hq' hb' hp' hT' h₀ hs
  rcases le_or_gt (a*D) p with cap|cap
  · exact balanced_capacity d a g B D b T q p hpq hq' hb' hp' hT' cap
  have hn : ¬ (0<d ∨ a<g ∨ D<B):=fun h => small ⟨by omega,by omega,cap,h⟩
  have budget:=common_budget d a g B D b T q p hq' hb' hp' hT' hs
  have hd:d=0:=Nat.eq_zero_of_not_pos (fun h => hn (.inl h))
  have ha:g≤a:=le_of_not_gt (fun h => hn (.inr (.inl h)))
  have hB:B≤D:=le_of_not_gt (fun h => hn (.inr (.inr h)))
  rw [hd] at hq' hb' hp' hT'
  simp only [zero_add,one_mul,zero_mul,add_zero] at hq' hb' hp' hT'
  exact binary_aligned_witness a g B D b T q p ha hB hpq
    (by omega) (by omega) (by omega) (by omega) (by omega)
theorem blocks_repair : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H3 := by
  intro u k R J b T q p hk hj hpq hq hb hp hT hs d e a g B D ho hc hx he need
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hj
  have hg:0<g:=Nat.sub_pos_of_lt (Nat.mod_lt u hk)
  have hD:0<D:=Nat.sub_pos_of_lt (Nat.mod_lt R hj)
  have hq':q=3*((d+1)*a+d*g)+2*(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hq
  have hb':b=2*((d+1)*a+d*g)+(a+g):=by dsimp [d,g,a];rw [hl',hl];exact hb
  have hp':p=3*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hp
  have hT':T=2*((e+1)*B+e*D)+(B+D):=by dsimp [e,D,B];rw [ht',ht];exact hT
  change Spans (I:=Fin 3) (J:=Fin b) (K:=Fin T) (R:=Fin p ⊕ Fin (q-p))
    (Sum.elim (fun _ => true) (fun _ => false))
  rw [← owner_formula]
  change Witness b T q p
  rw [← he] at hp' hT'
  obtain ⟨ha,hB,hz,hn⟩:=need
  have cap:=common_budget d a g B D b T q p hq' hb' hp' hT' hs
  exact partial_lift d a g B D b T q p hq' hb' hp' hT'
    (extra_done d a g B D q p hg hc hx hq' hp' ha hg hB hD hz cap hn)
theorem blocks_glue : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H4 := by
  intro blocks b c hb _ hc r₀ u₀ k₀ R₀ J₀ hyp gate
  have hs:=hyp.1
  have ha:let r:=expected b c;let u:=2*b-r;let k:=2*r-3*b;4*(k-u%k)≤3*(u%k):=gate
  let r:=expected b c
  let k:=2*r-3*b
  let u:=2*b-r
  let T:=c-b-1
  let p:=b+u
  let R:=k-T
  let J:=3*T-2*k
  have hm:=global_path_parameters b c hb (by omega) hc
  obtain ⟨hu,hk,_,_,hq,hb',_,_,_,hS⟩:=hm
  change 0<u at hu
  change 0<k at hk
  change r=3*u+2*k at hq
  change b=2*u+k at hb'
  change 0≤ slack b c r r at hS
  change 4*(k-u%k)≤3*(u%k) at ha
  have hm:= Nat.mod_lt u hk
  have ha' : 0<u%k := by omega
  have h₃:3≤k:=by omega
  have hu₂ : 2≤u := by have := Nat.mod_le u k;omega
  have hTk : T<k := by
    have :=NarrowStrip.width_gap_le b c r (by omega) hc (NarrowStrip.rank_budget b c)
    unfold T k
    omega
  have hp:p+k=r:=by unfold p;omega
  have hT:b+1+T=c:=by unfold T;omega
  have h₁:slack b (b+1) r p=0:= by
    have hi:(r:ℤ)+p=3*(b:ℤ):=by omega
    unfold slack
    push_cast
    nlinarith only [congrArg (fun x:ℤ => x*(b+1)) hi]
  have h₂:0≤ slack b T r k:=by
    have hi:slack b (b+1) r p + slack b T r k=slack b c r r:= by
      have hj:(b:ℤ)+1+T=c:=by omega
      have hk':(p:ℤ)+k=r:=by omega
      unfold slack
      push_cast
      nlinarith only [congrArg (fun x:ℤ => r*x) hj,congrArg (fun x:ℤ => 3*b*x) hj,
        congrArg (fun x:ℤ => x*(b+1)) hk']
    omega
  have hL:Witness b (b+1) r p:=by
    have he:p=3*(u-1)+(k+3):=by unfold p;omega
    unfold Witness
    rw [owner_formula]
    exact blocks u k (u-1) (k+3) b (b+1) r p hk (by omega) (by omega)
      hq hb' he (by omega) h₁.ge (first_order u k h₃ ha')
      ha (by omega)
  have hR:Witness b T r k:=by
    by_cases hd:3*T≤2*k
    · exact partial_dense b T r k (by omega) (by omega) (by omega) hd
    have hr:0<R:=Nat.sub_pos_of_lt hTk
    have hj:0<J:=Nat.sub_pos_of_lt (by omega)
    have he:k=3*R+J:=by unfold R J;omega
    have ht:T=2*R+J:=by unfold R J;omega
    have hi:=split_capacity u k R J b T r k hq hb' he ht h₂
    unfold Witness
    rw [owner_formula]
    exact blocks u k R J b T r k hk hj (by omega)
      hq hb' he ht h₂ (second_order u k R J hk hj hr hi)
      ha (by unfold p at hp;omega)
  rw [← hp] at hL hR
  have hw := SupportedGluing.two_blocks hL hR
  rw [hp,hT] at hw
  exact bounded_of_complex hw

#print axioms blocks_unequal
#print axioms blocks_aligned
#print axioms blocks_repair
#print axioms blocks_glue
end ResearchVerification.Friedland.RectH2.CommonFloor

#oma_guard reduction OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.main OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1.H1 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H1 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H3 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.H4
#print axioms OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H1_R1.main
