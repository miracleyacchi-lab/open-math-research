import SplitNestedGeneric167
import Mathlib.LinearAlgebra.Vandermonde
import SplitGateProduct160
import SplitPilot31Common162

namespace RectangularH3.SmallWide.Split167
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split161
noncomputable section

def offset {n m : ℕ} (a : ℕ) (h : a+n≤m) : Fin n ↪ Fin m where
  toFun i := ⟨a+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j h; exact Fin.ext (by have e := congrArg Fin.val h; change a+i.val=a+j.val at e; omega)

theorem offset_val {n m : ℕ} (a : ℕ) (h : a+n≤m) (i : Fin n) :
    (offset a h i).val=a+i.val := rfl

def labels14 (base n : ℕ) (hl : 79≤base) (hh : base+n≤553) : Labels 39 n where
  own := offset 553 (by decide)
  successor := offset 0 (by decide)
  recv := offset 39 (by decide)
  completion := offset base (by omega)
  disjoint := by
    rintro (i|i|i|i) (j|j|j|j) h
    all_goals have hi := i.isLt; have hj := j.isLt; have he := congrArg Fin.val h
    all_goals simp only [Sum.elim_inl,Sum.elim_inr,offset_val] at he
    all_goals try omega
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals exact Fin.ext (by omega)

def labels13 (base n : ℕ) (hl : 79≤base) (hh : base+n≤513) : Labels 40 n where
  own := offset 513 (by decide)
  successor := offset 553 (by decide)
  recv := offset 39 (by decide)
  completion := offset base (by omega)
  disjoint := by
    rintro (i|i|i|i) (j|j|j|j) h
    all_goals have hi := i.isLt; have hj := j.isLt; have he := congrArg Fin.val h
    all_goals simp only [Sum.elim_inl,Sum.elim_inr,offset_val] at he
    all_goals try omega
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals exact Fin.ext (by omega)

def tailFree (w q d : ℕ) (hfit : w+q≤40) (hd : d≤w) : Fin d ↪ Fin 40 where
  toFun j := ⟨if j.val<q then w+j.val else j.val-q,by have := j.isLt; split <;> omega⟩
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val h
    change (if i.val<q then w+i.val else i.val-q)=(if j.val<q then w+j.val else j.val-q) at he
    apply Fin.ext
    split at he <;> split at he <;> omega

def free14 : Fin 13 ↪ Fin 40 := tailFree 14 12 13 (by decide) (by decide)
def free13 : Fin 14 ↪ Fin 40 := tailFree 15 10 14 (by decide) (by decide)

def seed (k : ℕ) : Matrix (Fin 40) (Fin k) ℂ := fun i j => (i.val : ℂ)^j.val

theorem seed_det (k : ℕ) (e : Fin k ↪ Fin 40) : ((seed k).submatrix e id).det≠0 := by
  let x : Fin 40 → ℂ := fun i => i.val
  have h : Function.Injective x := fun i j hw => Fin.ext (Nat.cast_injective hw)
  change (Matrix.vandermonde (x ∘ e)).det≠0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (h.comp e.injective)

theorem coeff_independent {s d u v : ℕ} (w : ℕ)
    (hsize : (66-s)+d=40) (hd : d≤w) (hw : w≤40)
    (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (hU : ∀ j,w≤(U j).val) :
    LinearIndependent ℂ (coeff w E U V (seed (66-s))) := by
  let C : Fin d ↪ Fin 40 := Fin.castLEEmb (hd.trans hw)
  obtain ⟨E₀,hE₀⟩ := packet_pivot_equiv97 hsize C
  refine slot_fixed_frame_independent _ E E₀ (seed_det _ _) (seed_det _ _) w ?_ U hU V
  intro j
  rw [hE₀]
  change j.val<w
  exact j.isLt.trans_le hd

theorem successor_frame (R : Rec) (s : ℕ) (h : s+(66-s)=66) (hs : 66-s≤40) :
    ∃ S : Fin s ⊕ Fin (66-s) ≃ Fin 66, ∀ i j,outPart S i≠outPart R j := by
  let C : Fin (66-s) ↪ Fin 66 := (Fin.castLEEmb hs).trans (inPart R)
  obtain ⟨S,hS⟩ := packet_pivot_equiv97 h C
  refine ⟨S,fun i j => ?_⟩
  rw [hS]
  intro he
  have h' : R (.inl (Fin.castLEEmb hs i))=R (.inr j) := he
  have hh := R.injective h'
  cases hh

abbrev Tag := Fin 6 ⊕ (Unit ⊕ Fin 4)

def actualSlot : Tag → Fin 39
  | .inl t => ⟨6+t.val,by have := t.isLt; omega⟩
  | .inr (.inl _) => 12
  | .inr (.inr t) => ⟨26+t.val,by have := t.isLt; omega⟩

def reg14 (t : Fin 6) : Labels 39 12 :=
  labels14 (151+12*t.val) 12 (by have := t.isLt; omega) (by have := t.isLt; omega)
def exc14 : Labels 39 15 := labels14 223 15 (by decide) (by decide)
def reg13 (t : Fin 4) : Labels 40 17 :=
  labels13 (401+17*t.val) 17 (by have := t.isLt; omega) (by have := t.isLt; omega)

def units14 (t : Fin 6) : Fin (t.val+1) ↪ Fin 40 :=
  offset 14 (by have := t.isLt; omega)
def survives14 (t : Fin 6) : Fin (13-t.val) ↪ Fin 13 :=
  offset t.val (by omega)
def units14Exc : Fin 7 ↪ Fin 40 where
  toFun j := ⟨if j.val<6 then 14+j.val else 23,by have := j.isLt; split <;> omega⟩
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val h
    change (if i.val<6 then 14+i.val else 23)=(if j.val<6 then 14+j.val else 23) at he
    apply Fin.ext
    split at he <;> split at he <;> omega
def survives14Exc : Fin 4 ↪ Fin 13 := offset 9 (by decide)
def units13 (t : Fin 4) : Fin (t.val+1) ↪ Fin 40 :=
  offset 21 (by have := t.isLt; omega)
def survives13 (t : Fin 4) : Fin (8-t.val) ↪ Fin 14 :=
  offset (6+t.val) (by have := t.isLt; omega)

def axes {u v n : ℕ} (h : (u+v)+n=26) : Index u v n ≃ Fin 26 :=
  ((Equiv.sumCongr (finSumFinEquiv : Fin u ⊕ Fin v ≃ Fin (u+v)) (Equiv.refl (Fin n))).trans
    finSumFinEquiv).trans (finCongr h)

def axes14 (t : Fin 6) : Index (t.val+1) (13-t.val) 12 ≃ Fin 26 :=
  axes (by have := t.isLt; omega)
def axes14Exc : Index 7 4 15 ≃ Fin 26 := axes (by decide)
def axes13 (t : Fin 4) : Index (t.val+1) (8-t.val) 17 ≃ Fin 26 :=
  axes (by have := t.isLt; omega)

abbrev S0 := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev S14 := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev D14 := Fin 27 ⊕ Fin 13 ≃ Fin 40
abbrev D13 := Fin 26 ⊕ Fin 14 ≃ Fin 40

def receiver1Nested (R : Rec) (S : S0) (S' : S14) (E : D14) (E' : D13) :
    Tag → Matrix (Fin 26) (Fin 26) P
  | .inl t => nestedMatrix (reg14 t) R S E (units14 t) (survives14 t) 14 (axes14 t)
  | .inr (.inl _) => nestedMatrix exc14 R S E units14Exc survives14Exc 14 axes14Exc
  | .inr (.inr t) => nestedMatrix (reg13 t) R S' E' (units13 t) (survives13 t) 15 (axes13 t)

set_option maxRecDepth 4000 in
/-- Every receiver-1 nested seat has an actual fixed raw polynomial
minor. The two successor frames and two donor frames are shared by
all their respective tickets, at any prescribed receiver frame R. -/
theorem receiver1_nested_locals (R : Rec) :
    ∃ (S : S0) (S' : S14) (E : D14) (E' : D13),
      (∀ j,outPart E j=free14 j) ∧ (∀ j,outPart E' j=free13 j) ∧
      ∀ t : Tag,∃ x : RawVar 593 66 → ℂ, (receiver1Nested R S S' E E' t).map (eval x)=1 := by
  obtain ⟨S,hS⟩ := successor_frame R 39 (by decide) (by decide)
  obtain ⟨S',hS'⟩ := successor_frame R 40 (by decide) (by decide)
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  obtain ⟨E',hE'⟩ := packet_pivot_equiv97 (show 26+14=40 by decide) free13
  refine ⟨S,S',E,E',hE,hE',fun t => ?_⟩
  rcases t with t|_|t
  · exact nested_local (reg14 t) R S E (units14 t) (survives14 t) 14 (axes14 t) hS
      (seed 27) (coeff_independent (s:=39) (d:=13) 14 (by decide) (by decide) (by decide) E _ _ (by
        intro j; change 14≤14+j.val; omega))
  · exact nested_local exc14 R S E units14Exc survives14Exc 14 axes14Exc hS
      (seed 27) (coeff_independent (s:=39) (d:=13) 14 (by decide) (by decide) (by decide) E _ _ (by
        intro j; change 14≤(if j.val<6 then 14+j.val else 23); split <;> omega))
  · exact nested_local (reg13 t) R S' E' (units13 t) (survives13 t) 15 (axes13 t) hS'
      (seed 26) (coeff_independent (s:=40) (d:=14) 15 (by decide) (by decide) (by decide) E' _ _ (by
        intro j; change 15≤21+j.val; omega))

/-- Local witnesses combine on one raw point without changing any of
the fixed matrices; an arbitrary additional nonzero gate is retained. -/
theorem receiver1_nested_common (R : Rec) :
    ∃ (S : S0) (S' : S14) (E : D14) (E' : D13),
      (∀ j,outPart E j=free14 j) ∧ (∀ j,outPart E' j=free13 j) ∧
      ∀ den : P,den≠0 → ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
        ∀ t : Tag,Function.Surjective ((receiver1Nested R S S' E E' t).map (eval x)).mulVec := by
  obtain ⟨S,S',E,E',hE,hE',h⟩ := receiver1_nested_locals R
  refine ⟨S,S',E,E',hE,hE',fun den hd => RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open
    (receiver1Nested R S S' E E') ?_ hd⟩
  intro t
  obtain ⟨x,hx⟩ := h t
  exact ⟨x,by rw [hx]; intro y; exact ⟨y,Matrix.one_mulVec y⟩⟩

#print axioms receiver1_nested_locals
#print axioms receiver1_nested_common
end
end RectangularH3.SmallWide.Split167
