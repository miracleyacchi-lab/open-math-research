import PencilHeteroGlue
import PencilEvenSlice
import PencilSingleSlice

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

abbrev Slot (n : ℕ) := Fin n ⊕ Unit

def Lanes {n : ℕ} (P Q : Type) : Slot n → Type
  | .inl _ => P
  | .inr _ => Q

instance {n : ℕ} {P Q : Type} (g : Slot n) [Fintype P] [Fintype Q] :
    Fintype (Lanes P Q g) := by cases g <;> unfold Lanes <;> infer_instance

instance {n : ℕ} {P Q : Type} (g : Slot n) [DecidableEq P] [DecidableEq Q] :
    DecidableEq (Lanes P Q g) := by cases g <;> unfold Lanes <;> infer_instance

def flatten {n : ℕ} {P Q : Type} : (Σ g : Slot n, Lanes P Q g) ≃ ((Fin n × P) ⊕ Q) where
  toFun
    | ⟨.inl g,k⟩ => .inl (g,k)
    | ⟨.inr _,k⟩ => .inr k
  invFun
    | .inl (g,k) => ⟨.inl g,k⟩
    | .inr k => ⟨.inr (),k⟩
  left_inv := by
    rintro ⟨g|g,k⟩
    · rfl
    · cases g
      rfl
  right_inv := by rintro (⟨g,k⟩|k) <;> rfl

def tailMark {n s : ℕ} {P : Type} (z : P → Bool → ℂ) :
    ∀ g : Slot n, Lanes P (Fin s) g → Lanes Bool Unit g → ℂ
  | .inl _ => z
  | .inr _ => fun _ _ => 1

theorem join_tail {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    [DecidableEq I] [DecidableEq J] {a b n r t s : ℕ}
    (hA : Fintype.card I=a) (hB : Fintype.card J=b) (hc : Fintype.card P=t)
    (hmark : n*t+s≤r) (hs : s≤a) (hs' : s≤b) (hspace : (a-s)*(b-s)≤r-s)
    (mark : P → Bool → ℂ)
    (pairFull : ∀ q : P ↪ Fin r, ∃ p : Var I J r → ℂ,
      Function.Surjective ((matrix q mark).map (eval p)).mulVec) :
    GridSpan a b (2*n+1) r := by
  classical
  let A : I ≃ Fin a := Fintype.equivFinOfCardEq hA
  let B : J ≃ Fin b := Fintype.equivFinOfCardEq hB
  let C : (Σ g : Slot n, Lanes Bool Unit g) ≃ Fin (2*n+1) := flatten.trans
    (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]))
  obtain ⟨q⟩ : Nonempty ((Σ g : Slot n, Lanes P (Fin s) g) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr flatten]
    simpa [hc] using hmark
  apply grid A B C q (tailMark mark)
  rintro (g|g)
  · exact pairFull (owner q (.inl g))
  · exact singleton (by simpa [hA] using hs) (by simpa [hB] using hs')
      (by simpa [hA,hB] using hspace) (owner q (.inr g))

theorem grid_odd_tail {a b n r t s : ℕ} (ht : 3≤t) (ha : t≤a) (hab : a≤b) (hs : s≤a)
    (hmark : n*t+s≤r) (hpair : 2*(a*b)≤2*r+t*L a b) (hsingle : (a-s)*(b-s)≤r-s) :
    GridSpan a b (2*n+1) r := by
  by_cases ho : t%2=1
  · let v := t/2
    let d := a-t
    let m := (b-a)/2
    let k := (b-a)%2
    have he : 2*v+1=t := by dsimp [v]; omega
    have hA : 2*v+1+d=a := by dsimp [d]; omega
    have hB : 2*v+1+d+(2*m+k)=b := by dsimp [m,k]; omega
    have hk : k≤1 := by dsimp [k]; omega
    have hv : 0<v := by dsimp [v]; omega
    have cost : 2*(Wide.need v d m k + t)+t*L a b = 2*(a*b)+k := by
      have hL : L a b=2*v+d+(2*v+d)+(2*m+k) := by unfold L; omega
      rw [hL,← he,← hA,← hB]
      unfold Wide.need
      ring
    have hcost : Wide.need v d m k≤r-t := by omega
    apply join_tail (I:=Axis v d) (J:=Wide.ColAxis v d m k) (P:=Head v)
      (t:=t) (s:=s) (by simpa [Axis,Head] using hA)
      (by simpa [Wide.ColAxis,Axis,Head,Wide.Extra,Nat.mul_comm m] using hB)
      (by simpa [Head] using he) hmark hs (hs.trans hab) hsingle pencil
    intro q
    have hcard : Fintype.card (Wide.More v d m k) ≤ r-Fintype.card (Head v) := by
      rw [show Fintype.card (Head v)=t by simpa [Head] using he]
      apply le_trans _ hcost
      exact le_of_eq (by simp [Wide.More,Ext,Wide.Extra,Wide.need]; ring)
    exact slice q pencil (fun i => .inl i) (fun i => .inl (.inl i))
      Wide.xx Wide.yy hcard (Wide.all_wide_cells hv)
  · let u := t/2
    let x := a-2*u
    let y := b-2*u
    have ht' : 2*u=t := by dsimp [u]; omega
    have hA : a=x+2*u := by dsimp [x]; omega
    have hB : b=y+2*u := by dsimp [y]; omega
    have hL : L a b+2=a+b := by unfold L; omega
    have cost : 2*(x*y+u*y+x*u+2*u)+(2*u)*L a b = 2*(a*b) := by
      calc
        _ = 2*(x*y+u*y+x*u)+(2*u)*(L a b+2) := by ring
        _ = _ := by rw [hL,hA,hB]; ring
    have hcost : x*y+u*y+x*u≤r-2*u := by rw [← ht'] at hpair; omega
    obtain ⟨f⟩ := evenMark_nonempty u
    apply join_tail (I:=Fin a) (J:=Fin b) (P:=EvenHeads u) (t:=t) (s:=s)
      (by simp) (by simp) (by simpa [EvenHeads,Nat.mul_comm u] using ht')
      hmark hs (hs.trans hab) hsingle (evenMark f)
    exact even_slice (by simpa [ht'] using ha) (by simpa [ht'] using ha.trans hab)
      (by simpa only [Fintype.card_fin] using hcost) f

#print axioms join_tail
#print axioms grid_odd_tail
end
end RectangularH3.ShortPencil.Hetero
