import PairLowOpen40
import PairDoubleSpec39
import PairNested39

/-! A common low vector serves both off-diagonal columns.
Each projected ordinary witness is used only to prove a nonempty open.
Their common specialization is taken before triangular elimination. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

def crossSide (p : Par I J K R A B C → ℂ) (v : J → ℂ) (d e : B) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Bool) ℂ
  | row, .inl col => matrix p row col
  | (i,j,k), .inr true => x p (.inr (.inl d)) i * z p (.inr (.inr e)) k * v j
  | (i,j,k), .inr false => x p (.inr (.inl e)) i * z p (.inr (.inr d)) k * v j

def openSide (p : Par I J K R A B C → ℂ) (v : J → ℂ) (w : I → ℂ) (e : B) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Unit) ℂ
  | row, .inl col => matrix p row col
  | (i,j,k), .inr _ => w i * z p (.inr (.inr e)) k * v j

theorem cross_bc (p : Par I J K R A B C → ℂ) (v : J → ℂ) (d e : B)
    (h : Function.Surjective (crossSide p v d e).mulVec) : Double I K J R A C B d e := by
  refine ⟨p ∘ parBC,v,reindex_surj rowBC (Equiv.sumCongr colBC (.refl _)) _ _ h ?_⟩
  rintro ⟨i,k,j⟩ ((⟨r,u|w|t⟩|⟨a,u⟩|⟨c,w⟩|⟨b,t⟩)|b')
  all_goals try cases b'
  all_goals simp [rowBC,colBC,parBC,matrix,x,y,z,mul_comm,doubleMat,crossSide]

theorem open_of_out (p : Par I J K R A B C → ℂ) (v : J → ℂ) (w : I → ℂ) (e : B)
    (h : Function.Surjective (outMat (p ∘ eBC) v w e).mulVec) :
    Function.Surjective (openSide p v w e).mulVec := by
  refine reindex_surj rowBC (Equiv.sumCongr colBC (.refl _)) _ _ h ?_
  rintro ⟨i,j,k⟩ ((⟨r,u|w|t⟩|⟨a,u⟩|⟨b,w⟩|⟨c,t⟩)|v') <;>
    simp [rowBC,colBC,eBC,parBC,matrix,x,y,z,mul_comm,outMat,openSide]

theorem two_chambers {d e : B} {d' e' : V}
    (hl : Extra I K J R A (C ⊕ S) B d e)
    (hr : Extra I L J S U (C ⊕ R) V d' e') :
    Double I (K ⊕ L) J (R ⊕ S) (A ⊕ U) C (B ⊕ V) (.inl e) (.inr e') := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : Par I K J R A (C ⊕ S) B ↪ Ω := eBC.trans injLeft
  let g : Par I L J S U (C ⊕ R) V ↪ Ω := eBC.trans injRight
  let D : I ↪ Ω := spareX40 (.inl e)
  let E : I ↪ Ω := spareX40 (.inr e')
  have hL := generic_out f E (fun t i => outside_left e' (eBC t) i) hl
  have hR := generic_out g D (fun t i => outside_right e (eBC t) i) hr
  obtain ⟨p,hp,hq⟩ := (hL.and hR).nonempty
  let w : Ω → ℂ := p ∘ Sum.inl
  let v : J → ℂ := p ∘ Sum.inr
  have h := open_of_out (w ∘ injLeft) v (w ∘ E) e hp
  have h' := open_of_out (w ∘ injRight) v (w ∘ D) e' hq
  refine cross_bc (zeroInactive w) v (.inl e) (.inr e') ?_
  refine supplied rowSplit _ _ _ h h' ?_ ?_
  · rintro (t|⟨⟩)
    · refine ⟨pick (.inl (colSplit (.inl t))) 1,?_,?_⟩
      · intro i
        rw [at_unit]
        exact left_left w i t
      · intro i
        rw [at_unit]
        exact right_left w i t
    · refine ⟨pick (.inr false) 1,?_,?_⟩
      · rintro ⟨i,j,k⟩
        rw [at_unit]
        rfl
      · rintro ⟨i,j,l⟩
        rw [at_unit]
        change x w (.inr (.inl (.inr e'))) i * 0 * v j = 0
        rw [mul_zero,zero_mul]
  · rintro (t|⟨⟩)
    · refine ⟨pick (.inl (colSplit (.inr t))) 1,?_⟩
      intro i
      rw [at_unit]
      exact right_right w i t
    · refine ⟨pick (.inr true) 1,?_⟩
      rintro ⟨i,j,l⟩
      rw [at_unit]
      rfl

#print axioms cross_bc
#print axioms open_of_out
#print axioms two_chambers
end
end RectangularH3.Split26.Pair39
