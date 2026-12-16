import PairMarked39
import PairGlue39

/-! Isolate a single coordinate of B. The added column is exactly
x[d] ⊗ y[e] ⊗ v, not a general independent tensor. The d-arm is on
the other side, and the e-arm is on that coordinate. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

def extraX (d : V) : XLab R B ((C ⊕ S) ⊕ Unit) ↪ XLab (R ⊕ S) (B ⊕ V) C where
  toFun
    | .inl r => .inl (.inl r)
    | .inr (.inl b) => .inr (.inl (.inl b))
    | .inr (.inr (.inl (.inl c))) => .inr (.inr c)
    | .inr (.inr (.inl (.inr s))) => .inl (.inr s)
    | .inr (.inr (.inr _)) => .inr (.inl (.inr d))
  inj' := by
    rintro (r|b|(c|s)|u) (r'|b'|(c'|s')|u') he <;> simp_all

def plusMap (d : V) :
    Par I J Unit R A B ((C ⊕ S) ⊕ Unit) ↪
      (Par I J (Unit ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C ⊕ J) where
  toFun
    | .inl (t,i) => .inl (.inl (extraX d t,i))
    | .inr (.inl (.inl r,j)) => .inl (.inr (.inl (.inl (.inl r),j)))
    | .inr (.inl (.inr (.inl a),j)) => .inl (.inr (.inl (.inr (.inl (.inl a)),j)))
    | .inr (.inl (.inr (.inr (.inl (.inl c))),j)) => .inl (.inr (.inl (.inr (.inr c),j)))
    | .inr (.inl (.inr (.inr (.inl (.inr s))),j)) => .inl (.inr (.inl (.inl (.inr s),j)))
    | .inr (.inl (.inr (.inr (.inr _)),j)) => .inr j
    | .inr (.inr (t,k)) => .inl (.inr (.inr (leftZ t,.inl k)))
  inj' := by
    rintro (⟨x,i⟩|⟨r|a|(c|s)|u,j⟩|⟨z,k⟩)
      (⟨x',i'⟩|⟨r'|a'|(c'|s')|u',j'⟩|⟨z',k'⟩) he <;> simp_all

def removeOne : Col I J Unit R A B (C ⊕ Unit) → Col I J Unit R A B C ⊕ Unit
  | .inl t => .inl (.inl t)
  | .inr (.inl t) => .inl (.inr (.inl t))
  | .inr (.inr (.inl t)) => .inl (.inr (.inr (.inl t)))
  | .inr (.inr (.inr (.inl c,k))) => .inl (.inr (.inr (.inr (c,k))))
  | .inr (.inr (.inr (.inr _,_))) => .inr ()

omit [DecidableEq L] [Fintype I] [Fintype J] [Fintype L] [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] in
theorem low_entry
    (p : (Par I J (Unit ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C ⊕ J) → ℂ)
    (d : V) (i : Row I J Unit) (t : Col I J Unit R A B ((C ⊕ S) ⊕ Unit)) :
    matrix (p ∘ plusMap d) i t =
    Sum.elim (fun m => matrix ((p ∘ Sum.inl) ∘ injLeft) i m)
      (fun _ => x (p ∘ Sum.inl) (.inr (.inl (.inr d))) i.1 * p (.inr i.2.1))
      (removeOne t) := by
  rcases i with ⟨i,j,⟨⟩⟩
  rcases t with ⟨r,u|v|w⟩|⟨a,u⟩|⟨b,v⟩|⟨(c|s)|d',w⟩
  all_goals rfl

def sideMat (p : Par I J K R A B C → ℂ) (v : J → ℂ) (d e : B) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Unit) ℂ
  | row, .inl col => matrix p row col
  | (i,j,k), .inr _ => x p (.inr (.inl d)) i * z p (.inr (.inr e)) k * v j

theorem side_bc (p : Par I J K R A B C → ℂ) (v : J → ℂ) (d e : B)
    (h : Function.Surjective (sideMat p v d e).mulVec) : Extra I K J R A C B d e := by
  refine ⟨p ∘ parBC,v,reindex_surj rowBC (Equiv.sumCongr colBC (.refl _)) _ _ h ?_⟩
  rintro ⟨i,k,j⟩ ((⟨r,u|w|t⟩|⟨a,u⟩|⟨c,w⟩|⟨b,t⟩)|v') <;>
    simp [rowBC,colBC,parBC,matrix,x,y,z,mul_comm,extraMat,sideMat]

theorem free_ne {σ : Type} (t : σ) : Contact.Generic (fun p : σ → ℂ => p t ≠ 0) :=
  ⟨MvPolynomial.X t,X_ne_zero t,fun p h => by simpa using h⟩

theorem low_join (d : V) (e : B)
    (hl : Realized I J Unit R A B ((C ⊕ S) ⊕ Unit))
    (hr : Realized I J L S U V (C ⊕ R)) :
    Extra I (Unit ⊕ L) J (R ⊕ S) (A ⊕ U) C (B ⊕ V) (.inr d) (.inl e) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let Ω := Par I J (Unit ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let g : Par I J L S U V (C ⊕ R) ↪ (Ω ⊕ J) := injRight.trans .inl
  let a : Ω := .inr (.inr (.inr (.inr (.inl e)),.inl ()))
  have HG := (Split26.generic (plusMap d) hl).and ((Split26.generic g hr).and (free_ne (Sum.inl a : Ω ⊕ J)))
  obtain ⟨p,hp,hq,hn⟩ := HG.nonempty
  let w : Ω → ℂ := p ∘ Sum.inl
  let v : J → ℂ := p ∘ Sum.inr
  let α := w a
  change α ≠ 0 at hn
  let m := sideMat (zeroInactive w) v (.inr d) (.inl e)
  refine side_bc (zeroInactive w) v (.inr d) (.inl e) ?_
  refine supplied rowSplit m _ _ hp hq ?_ ?_
  · intro t
    cases ht : removeOne t with
    | inl j =>
      refine ⟨pick (.inl (colSplit (.inl j))) 1,?_,?_⟩
      · intro i
        rw [at_unit,low_entry,ht]
        exact left_left w i j
      · intro i
        rw [at_unit]
        exact right_left w i j
    | inr u =>
      refine ⟨pick (.inr ()) α⁻¹,?_,?_⟩
      · rintro ⟨i,j,⟨⟩⟩
        rw [at_pick,low_entry,ht]
        let β := x w (.inr (.inl (.inr d))) i
        change β * α * v j * α⁻¹ = β * v j
        calc
          _ = β * v j * (α * α⁻¹) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hn,mul_one]
      · rintro ⟨i,j,l⟩
        rw [at_pick]
        change x w (.inr (.inl (.inr d))) i * 0 * v j * α⁻¹ = 0
        rw [mul_zero,zero_mul,zero_mul]
  · intro t
    refine ⟨pick (.inl (colSplit (.inr t))) 1,?_⟩
    intro i
    rw [at_unit]
    exact right_right w i t

#print axioms low_entry
#print axioms low_join
end
end RectangularH3.Split26.Pair39
