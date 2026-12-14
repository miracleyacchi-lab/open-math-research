import FloorBranches
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

/- Split the two owner blocks into local right-hand regimes.
The gluing statement takes a witness on any admissible block. -/
def H1 : Prop :=
  ∀ b T q p:ℕ, 0<T → T<p → p≤q →
    0≤(q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let U:=2*(b:ℤ)-q
    let L:=(q:ℤ)-b
    let G:=L-U-U
    let a:=U-G
    0<U → U<L → U<L-U → 0<G → 0<a → 3*a≤G → a≤(q:ℤ)-p →
    let V:=2*(T:ℤ)-p
    let R:=(p:ℤ)-T
    let J:=V-R
    let _D:=J-R
    (V≤R ∨ (0<J ∧ J≤R)) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H2 : Prop :=
  ∀ b T q p:ℕ, 0<T → T<p → p≤q →
    0≤(q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let U:=2*(b:ℤ)-q
    let L:=(q:ℤ)-b
    let G:=L-U-U
    let a:=U-G
    0<U → U<L → U<L-U → 0<G → 0<a → 3*a≤G → a≤(q:ℤ)-p →
    let V:=2*(T:ℤ)-p
    let R:=(p:ℤ)-T
    let J:=V-R
    let D:=J-R
    (0<R ∧ R<J ∧ R≤D) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H3 : Prop :=
  ∀ b T q p:ℕ, 0<T → T<p → p≤q →
    0≤(q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let U:=2*(b:ℤ)-q
    let L:=(q:ℤ)-b
    let G:=L-U-U
    let a:=U-G
    0<U → U<L → U<L-U → 0<G → 0<a → 3*a≤G → a≤(q:ℤ)-p →
    let V:=2*(T:ℤ)-p
    let R:=(p:ℤ)-T
    let J:=V-R
    let D:=J-R
    (0<R ∧ R<J ∧ 0<D ∧ D<R) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

def H4 : Prop :=
  (∀ b T q p:ℕ, 0<T → T<p → p≤q →
    0≤(q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let U:=2*(b:ℤ)-q
    let L:=(q:ℤ)-b
    let G:=L-U-U
    let a:=U-G
    0<U → U<L → U<L-U → 0<G → 0<a → 3*a≤G → a≤(q:ℤ)-p →
    let V:=2*(T:ℤ)-p
    let R:=(p:ℤ)-T
    let J:=V-R
    let _D:=J-R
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
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ u/k=0) →
    26*b<15*r ∧ 4*r<7*b →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro unequal aligned unbalanced glue
  apply glue
  intro b T q p ht hp hpq hs U L G a hu huL huk hg ha ha3 hf V R J D
  by_cases e:V≤R ∨ (0<J ∧ J≤R)
  · exact unequal b T q p ht hp hpq hs hu huL huk hg ha ha3 hf e
  have hr:0<R:=by unfold R;omega
  by_cases f:R≤D
  · exact aligned b T q p ht hp hpq hs hu huL huk hg ha ha3 hf (by unfold J at *;omega)
  exact unbalanced b T q p ht hp hpq hs hu huL huk hg ha ha3 hf (by unfold D J at *;omega)
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity FourierPoles Chain
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

theorem strip_owner {I J:Type} : (leftOwner : I ⊕ J→Bool)=
    Sum.elim (fun _ => true) (fun _ => false):=by
  funext i
  cases i <;> rfl

theorem strip_first : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro b T q p ht hp hpq hs U L G a hu huL huk hg ha ha3 hf V R J D he
  have h:NarrowChart b T q p:=⟨ht,hp,hpq,hs,hu,huL,huk,hg,ha,ha3,hf⟩
  suffices hw:Witness b T q p by
    unfold Witness at hw
    rw [strip_owner] at hw
    exact hw
  rcases he with he|he
  · exact dense_gate b T q p h he
  exact UnequalFloorWitness.unequal_gate b T q p h he
#print axioms strip_first
theorem strip_aligned : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro b T q p ht hp hpq hs U L G a hu huL huk hg ha ha3 hf V R J D he
  have h:NarrowChart b T q p:=⟨ht,hp,hpq,hs,hu,huL,huk,hg,ha,ha3,hf⟩
  suffices hw:Witness b T q p by
    unfold Witness at hw
    rw [strip_owner] at hw
    exact hw
  exact aligned_gate b T q p h he
#print axioms strip_aligned
theorem strip_unbalanced : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro b T q p ht hp hpq hs U L G a hu huL huk hg ha ha3 hf V R J D he
  have h:NarrowChart b T q p:=⟨ht,hp,hpq,hs,hu,huL,huk,hg,ha,ha3,hf⟩
  suffices hw:Witness b T q p by
    unfold Witness at hw
    rw [strip_owner] at hw
    exact hw
  exact unbalanced_witness h he (unbalanced_local h he)
#print axioms strip_unbalanced
theorem strip_glue : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H4 := by
  intro block b c hb hs hc r u k v j _ h
  have applyBlock {w t : ℕ} (x:NarrowChart b w r t) : Witness b w r t:=by
    unfold Witness
    rw [strip_owner]
    exact block b w r t x.width_pos x.owners_gt x.owners_le x.slack_nonneg x.left_pos
      x.left_small x.left_floor_zero x.positive_G x.positive_a0 x.three_a0 x.free_labels
  obtain ⟨T₁,T₂,p₁,p₂,hT,hp,_,_,_,_,_,_,h₁,h₂⟩ :=
    NarrowStrip.split b c hb hs hc h.1 h.2
  have l:=applyBlock h₁
  have z:=applyBlock h₂
  change p₁+p₂=r at hp
  rw [← hp] at l z
  have hw:=SupportedGluing.two_blocks l z
  rw [hT,hp] at hw
  exact bounded_of_complex hw
#print axioms strip_glue
end ResearchVerification.Friedland.RectH2.CommonFloor
