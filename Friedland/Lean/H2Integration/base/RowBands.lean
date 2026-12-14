import SquareScope
namespace ResearchVerification.Friedland.SquareH2.RowBands
open SquareWidthAnchors DiagonalStack DiagonalStack.Gram DiagonalStack.Frozen
open _root_.Friedland.Word.Multiplication LiteralParameterGlue
noncomputable section
local instance prBands : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def row {n : ℕ} (A X : M n) (i : Fin n) : Bool :=
  let z := mix A X 1 i Finset.univ
  decide (z = 1009*((z / 1009) &&& limit n))

def band {n : ℕ} (A X : M n) (lo len : ℕ) :=
  decide (∀ i : Fin n,lo ≤ i.val → i.val < lo+len → row A X i=true)

theorem all_bands {n : ℕ} (A X : M n) (len count : ℕ)
    (hl : 0 < len) (hn : n ≤ count*len) :
    test A X 1=true ↔ ∀ j : Fin count,band A X (j.val*len) len=true := by
  constructor
  · intro h j
    unfold band
    apply decide_eq_true
    intro i _ _
    exact decide_eq_true (of_decide_eq_true h i)
  intro h
  unfold test
  apply decide_eq_true
  intro i
  have hj : i.val/len < count := (Nat.div_lt_iff_lt_mul hl).mpr (i.isLt.trans_le hn)
  have hi : i.val/len*len ≤ i.val := Nat.div_mul_le_self _ _
  have hu : i.val < i.val/len*len+len := by
    have he := Nat.div_add_mod i.val len
    rw [mul_comm len] at he
    have := Nat.mod_lt i.val hl
    omega
  have hr := of_decide_eq_true (h ⟨i.val/len,hj⟩) i hi hu
  exact of_decide_eq_true hr

def Banded (c : Profile) (len : ℕ) : Prop :=
  ∃ hc : 1 ≤ c.copies, ∃ hq : c.copies ≤ c.q, ∃ P : Factors c,
    ∃ Q : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R,
      (∀ i,∀ j : Fin ((nb c.a c.h)/len+1),
        band (normal (border (block c hq i))) (P i) (j.val*len) len=true) ∧
      ∀ j : Fin ((nc c.a c.h)/len+1),band (rawTotal c hc hq P) Q (j.val*len) len=true

theorem covers (n len : ℕ) (hl : 0 < len) : n ≤ (n/len+1)*len := by
  have e := Nat.div_add_mod n len
  have := Nat.mod_lt n hl
  rw [mul_comm len] at e
  rw [add_mul,one_mul]
  omega

theorem banded_iff (c : Profile) (len : ℕ) (hl : 0 < len) : Banded c len ↔ RowTests c := by
  constructor
  · rintro ⟨hc,hq,P,Q,hP,hQ⟩
    exact ⟨hc,hq,P,Q,fun i => (all_bands _ _ len _ hl (covers _ len hl)).mpr (hP i),
      (all_bands _ _ len _ hl (covers _ len hl)).mpr hQ⟩
  · rintro ⟨hc,hq,P,Q,hP,hQ⟩
    exact ⟨hc,hq,P,Q,fun i => (all_bands _ _ len _ hl (covers _ len hl)).mp (hP i),
      (all_bands _ _ len _ hl (covers _ len hl)).mp hQ⟩

def index (j : Fin 87) := seed (Fixed89.pick (Fixed88.pick (Fixed87.pick j)))

theorem one (j : Fin 87) (len : ℕ) (hl : 0 < len)
    (h : Banded (atIndex (index j)) len) :
    BoundedSquare (Fixed87.pair j).1 (Fixed87.pair j).2 := by
  unfold Fixed87.pair Fixed88.pair Fixed89.pair
  rw [← seed_pair]
  refine at_index _ ((compact_iff _ ?_ ?_).mp
    ((products_iff _).mp (of_rows _ ((banded_iff _ len hl).mp h))))
  all_goals
    have he := aligned (index j)
    simp only [agrees,decide_eq_true_eq] at he
    first | exact he.2.2.2.2.2.1 | exact he.2.2.2.2.2.2

theorem exact_of_mixed (h : ∀ j : Fin 87,
    BoundedSquare (Fixed87.pair j).1 (Fixed87.pair j).2 ∨
    ∃ len,0 < len ∧ Banded (atIndex (index j)) len) : SquareOfficial.H2 := by
  apply SquareOfficial.exact_iff.mpr
  intro j
  rcases h j with h|⟨len,hl,h⟩
  · exact h
  · exact one j len hl h
end
end ResearchVerification.Friedland.SquareH2.RowBands
