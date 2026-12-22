import X2MarkedOriginalRosterCounts0534
import EarlyBalancedOwners100
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace RectangularH3.X2
open RectangularH3.X1 RectangularH3.EarlyTransport46
open scoped BigOperators

variable {a R : ℕ} {B Q T : Fin a → Type*}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

/-- Exact available original labels: basic roster omits g,p,i.
The extra roster omits g,p,j, and the primary i contributes only Q.
A marked ordinary owner contributes BOTH Q and its available T.
Together these rosters use every site counted in (75), exactly once.
Thus the genuine budget (75), with nonnegative slack, proves the
basic-plus-extra capacity without an artificial basic-only inequality. -/
theorem x2_original_extra_roster_capacity0615
    (ha : 0<a) (g p i j : Fin a) (hgp : g≠p) (hig : i≠g) (hip : i≠p)
    (hjg : j≠g) (hjp : j≠p) (hji : j≠i)
    (hM : ∀u,Fintype.card (B u)+Fintype.card (Q u)+Fintype.card (T u)=balancedOwner100 a R u)
    (δ σ : ℕ) :
    let basic := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let extra := (Finset.univ : Finset (Σ u, Q u⊕T u)).filter
      (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠j ∧ (l.1≠i ∨ l.2.isLeft))
    let M := balancedOwner100 a R
    let N := R-M g-M p
    basic.card+extra.card+Fintype.card (B i)+Fintype.card (T i)+
      Fintype.card (Q j)+Fintype.card (T j)=N ∧
    (δ= N-Fintype.card (B i)-Fintype.card (T i)-Fintype.card (Q j)-Fintype.card (T j)-σ →
      δ≤basic.card+extra.card) := by
  classical
  intro basic extra M N
  let P (u : Fin a) : Finset (B u) := if u≠g∧u≠p∧u≠i then Finset.univ else ∅
  let A (u : Fin a) : Finset (Q u⊕T u) :=
    if u = g ∨ u = p ∨ u = j then ∅
    else if u=i then Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩ else Finset.univ
  have hb : basic=Finset.univ.sigma P := by
    ext l
    by_cases h : l.1≠g∧l.1≠p∧l.1≠i <;> simp [basic,P,h]
  have he : extra=Finset.univ.sigma A := by
    ext l
    rcases l with ⟨u,l⟩
    by_cases h : u=g∨u=p∨u=j
    · rcases h with h|h|h <;> subst u <;> simp [extra,A]
    · have h' : u≠g∧u≠p∧u≠j := by tauto
      by_cases hi : u=i
      · subst u
        cases l <;> simp [extra,A,hig,hip,Ne.symm hji]
      · simp [extra,A,h',hi]
  have hPer (u : Fin a) :
      (P u).card+(A u).card+
        (if u=g then M g else 0)+(if u=p then M p else 0)+
        (if u=i then Fintype.card (B i)+Fintype.card (T i) else 0)+
        (if u=j then Fintype.card (Q j)+Fintype.card (T j) else 0)=M u := by
    have h := hM u
    change Fintype.card (B u)+Fintype.card (Q u)+Fintype.card (T u)=M u at h
    by_cases hg : u=g
    · subst u
      simp [P,A,hgp,Ne.symm hig,Ne.symm hjg]
    · by_cases hp : u=p
      · subst u
        simp [P,A,Ne.symm hgp,Ne.symm hip,Ne.symm hjp]
      · by_cases hi : u=i
        · subst u
          simp [P,A,hig,hip,Ne.symm hji]
          omega
        · by_cases hj : u=j
          · subst u
            simp [P,A,hjg,hjp,hji]
            omega
          · simp [P,A,hg,hp,hi,hj]
            omega
  have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin a))=Finset.univ)
    (fun u _ => hPer u)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hSum
  rw [balanced_owner_total100 ha] at hSum
  rw [hb,he,Finset.card_sigma,Finset.card_sigma]
  change _ + _ + _ + _ + _ + _ = R-M g-M p ∧ _
  constructor
  · omega
  · intro hδ
    omega

#print axioms x2_original_extra_roster_capacity0615
end RectangularH3.X2
