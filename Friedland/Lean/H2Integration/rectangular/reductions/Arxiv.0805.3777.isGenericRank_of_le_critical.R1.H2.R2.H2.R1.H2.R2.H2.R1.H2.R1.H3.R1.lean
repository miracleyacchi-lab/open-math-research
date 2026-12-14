import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

/- First prescribe the path lengths and the rank of the correction
table. The second implication lifts this table through the shared-label
diagonal test to the given partial tangent matrix. -/
def H1 : Prop :=
  ∀ A G B D:ℕ, G<A → D<B → 3*(A-G)≤G → 5*A+2*G-(4*B+D)≥A-G →
    ∃ (K I:Type) (_:Fintype K) (_:Fintype I) (_:DecidableEq K) (_:DecidableEq I)
      (l:K→ℕ) (s:I→ℕ) (t:ℕ),
    Fintype.card (Σ a:K, Fin (l a+1))=A ∧ Fintype.card (Σ a:K,Fin (l a))=G ∧
    Fintype.card (Σ i:I, Fin (s i+1))=B ∧ Fintype.card (Σ i:I,Fin (s i))=D ∧
    (∀ a,2≤l a) ∧
    ∃ (C:K→K→ℕ→ℂ) (V:I→I→ℕ→ℂ), (∀ i j u,s j<u → V i j u=0) ∧
      let M:Matrix (Σ b:K,Σ j:I,Fin (l b-s j)) {p:K × I // l p.1=t ∧ s p.2=t+1} ℂ :=
        fun r p => let d:=s r.2.1 + r.2.2.val
                   ∑ i ∈ Finset.range (d+1), C p.val.1 r.1 i * V p.val.2 r.2.1 (d-i)
      M.rank=min (∑ a:K,∑ i:I,(s i-l a)) (∑ a:K,∑ i:I,(l a-s i))

def H2 : Prop :=
  (∀ A G B D:ℕ, G<A → D<B → 3*(A-G)≤G → 5*A+2*G-(4*B+D)≥A-G →
    ∃ (K I:Type) (_:Fintype K) (_:Fintype I) (_:DecidableEq K) (_:DecidableEq I)
      (l:K→ℕ) (s:I→ℕ) (t:ℕ),
    Fintype.card (Σ a:K, Fin (l a+1))=A ∧ Fintype.card (Σ a:K,Fin (l a))=G ∧
    Fintype.card (Σ i:I, Fin (s i+1))=B ∧ Fintype.card (Σ i:I,Fin (s i))=D ∧
    (∀ a,2≤l a) ∧
    ∃ (C:K→K→ℕ→ℂ) (V:I→I→ℕ→ℂ), (∀ i j u,s j<u → V i j u=0) ∧
      let M:Matrix (Σ b:K,Σ j:I,Fin (l b-s j)) {p:K × I // l p.1=t ∧ s p.2=t+1} ℂ :=
        fun r p => let d:=s r.2.1 + r.2.2.val
                   ∑ i ∈ Finset.range (d+1), C p.val.1 r.1 i * V p.val.2 r.2.1 (d-i)
      M.rank=min (∑ a:K,∑ i:I,(s i-l a)) (∑ a:K,∑ i:I,(l a-s i))) →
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

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H3 := fun h lift => lift h
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
