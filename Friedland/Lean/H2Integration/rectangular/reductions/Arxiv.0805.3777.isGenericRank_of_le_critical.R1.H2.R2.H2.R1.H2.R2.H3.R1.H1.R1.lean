import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1
import Mathlib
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
