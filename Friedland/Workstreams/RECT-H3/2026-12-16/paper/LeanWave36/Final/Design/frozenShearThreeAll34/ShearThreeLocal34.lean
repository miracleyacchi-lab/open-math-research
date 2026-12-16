import ShearThreeTail34
import ShearThreeDuo34
import ShearThreeSolo34
import ShearPooledGate34

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open MvPolynomial
noncomputable section
variable {a b d f r : ℕ}

theorem finish3
    (P : ∀ j : Fin 3 → Col 3 d f,
      Pack (6+d) (fun S : Lab 3 d f => Owned 0 S → ∀ i, Done S (j i)))
    (Q : ∀ j : Fin (f%3) → Col 3 d f,
      ∃ k, 3*k≤2*(3+2*d)+(f%3)*(6+d)+2 ∧ Pack k (Tail3 j))
    (cost : 3*(3+2*d)+2*(3+2*d)+f*(6+d)≤3*r) : Covered 3 d f r := by
  let z : (Fin (f/3) × Fin 3 ⊕ Fin (f%3)) ≃ Fin f := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega)
  let u (i : Fin (f/3)) (k : Fin 3) : Col 3 d f := .inr (z (.inl (i,k)))
  let v (i : Fin (f%3)) : Col 3 d f := .inr (z (.inr i))
  obtain ⟨k,hk,K⟩ := Q v
  have U := Pack.each (fun i => P (u i))
  rw [Fintype.card_fin] at U
  have eq : f*(6+d)=3*(f/3*(6+d))+f%3*(6+d) := by
    calc
      _ = (3*(f/3)+f%3)*(6+d) := by rw [show 3*(f/3)+f%3=f by omega]
      _ = _ := by ring
  refine ⟨0,f/3*(6+d)+k,by omega,(U.zip K).map ?_⟩
  rintro S ⟨L,T⟩
  refine ⟨fun H => (T H).1,?_⟩
  intro H j
  obtain ⟨⟨i,l⟩|i,rfl⟩ := z.surjective j
  · exact L i H l
  exact (T H).2 i

theorem three_data (hd : d=1 ∨ d=2) (ha : a=3+d) (hb : b=3+2*d+f)
    (cost : 3*(a*b)≤3*r+(3+2*d)*L a b) : TripleData a b r (3+2*d) := by
  classical
  have X := price_identity (by decide : 1≤3) ha hb
  have H : Covered 3 d f r := by
    rcases hd with rfl|rfl
    · exact finish3 (triple1 0) (fun j => left1 j (by omega)) (by omega)
    exact finish3 (triple2 0) (fun j => left2 j (by omega)) (by omega)
  refine ⟨Owner 3 d,inferInstance,dir,card_owner,?_⟩
  intro q
  let A : Row 3 d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp only [Row,Fintype.card_sum,Fintype.card_fin,ha])
  let B : Col 3 d f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by unfold Col;rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  obtain ⟨z,k,hk,X,Y,h⟩ := H
  have hN : Fintype.card (Fin k)≤r-Fintype.card (Owner 3 d) := by
    rw [Fintype.card_fin,card_owner]
    omega
  refine Hetero.reindex_local A B q dir <| Hetero.shear_slice q dir (x z) y X Y hN ?_
  intro S left right diag prod i j
  have own : Owned z S := ⟨left,right,diag⟩
  obtain ⟨P,Q⟩ := h S prod
  cases j with
  | inl j => exact P own i j
  | inr j => exact Q own j i

theorem every_local {q : ℕ} (ha : 4≤a) (hq : a<q) (hb : q≤b) (hm : 2*q<3*a)
    (cost : 3*(a*b)≤3*r+q*L a b) : TripleData a b r q := by
  by_cases he : 4≤2*a-q
  · exact local_data hq hb hm.le he cost
  have eq : q=3+2*(q-a) := by omega
  rw [eq] at cost ⊢
  exact three_data (f:=b-q) (by omega) (by omega) (by omega) cost

#print axioms finish3
#print axioms three_data
#print axioms every_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
