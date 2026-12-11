import ResearchVerification.Friedland.SquareH2.CompactElimination1009
import ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

/-! Literal integer local certificates for the finite exceptions in the
existing even-square proof. The selected square minor is a submatrix of
the actual common-parameter polynomial matrix, not an unrelated rank test.
All integer data are executable; only the algebraic interpretation is
noncomputable. -/

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate

open Matrix MvPolynomial GroupedPolynomialAssembly
open scoped BigOperators Nat

variable {s r m : ℕ}

structure Layout where
  owners : Array ℕ
  groups : Array ℕ
  scales : Array ℤ

structure Data where
  rx : Array ℤ
  sx : Array ℤ
  yy : Array ℤ
  zz : Array ℤ
  columns : Array ℕ
  pivots : Array ℕ

def owner (L : Layout) (t : Fin r) : ℕ := L.owners[t.val]?.getD 0
def group (L : Layout) (t : Fin r) : ℕ := L.groups[t.val]?.getD 0
def scale (L : Layout) (t : Fin r) : ℤ := L.scales[t.val]?.getD 0

def valueAt (A : Array ℤ) (n i j : ℕ) : ℤ := A[i*n+j]?.getD 0

def block (i : Fin (2*s)) : ℕ := i.val/2

def first (b : Fin s) : Fin 2 ≃ {i : Fin (2*s) // block i=b.val} where
  toFun l := ⟨⟨2*b.val+l.val,by have hb := b.isLt; have hl := l.isLt; omega⟩,
    by change (2*b.val+l.val)/2=b.val; have hl := l.isLt; omega⟩
  invFun i := ⟨i.val.val%2,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (2*b.val+i.val)%2=i.val
    have h := i.isLt
    omega
  right_inv := by
    intro i
    apply Subtype.ext
    apply Fin.ext
    have h := i.property
    unfold block at h
    change 2*b.val+i.val.val%2=i.val.val
    omega

def xInt (L : Layout) (D : Data) (b : ℕ) (t : Fin r) (i : Fin 2) : ℤ :=
  if owner L t=b then valueAt D.rx 2 (group L t) i.val
  else if owner L t=b+1 then scale L t*valueAt D.sx 2 (group L t) i.val
  else 0

def yInt (D : Data) (t : Fin r) (j : Fin m) : ℤ := valueAt D.yy m t.val j.val
def zInt (D : Data) (t : Fin r) (j : Fin m) : ℤ := valueAt D.zz m t.val j.val

abbrev Row (m : ℕ) := Fin 2 × Fin m × Fin m
abbrev Col (r m : ℕ) := EqCol (Fin 2) (Fin m) (Fin m) (Fin r)

def rowCode (m : ℕ) : Row m ≃ Fin (2*(m*m)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def armCode (m : ℕ) : Fin 2 ⊕ (Fin m ⊕ Fin m) ≃ Fin (2+(m+m)) :=
  ((Equiv.refl (Fin 2)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def colCode (r m : ℕ) : Col r m ≃ Fin (r*(2+(m+m))+r*r) :=
  ((((Equiv.refl (Fin r)).prodCongr (armCode m)).trans finProdFinEquiv).sumCongr
    finProdFinEquiv).trans finSumFinEquiv

def colAt (D : Data) (hr : 0<r) (j : Fin (2*(m*m))) : Col r m :=
  (colCode r m).symm ⟨(D.columns[j.val]?.getD 0)%(r*(2+(m+m))+r*r),
    Nat.mod_lt _ (by positivity)⟩

def entry (L : Layout) (D : Data) (b : ℕ) (q : Row m) (c : Col r m) : ℤ :=
  match c with
  | .inl (t,.inl i) => if i=q.1 then yInt D t q.2.1*zInt D t q.2.2 else 0
  | .inl (t,.inr (.inl j)) =>
      if owner L t=b ∧ j=q.2.1 then xInt L D b t q.1*zInt D t q.2.2 else 0
  | .inl (t,.inr (.inr k)) =>
      if owner L t=b ∧ k=q.2.2 then xInt L D b t q.1*yInt D t q.2.1 else 0
  | .inr (t,u) =>
      if owner L t=b+1 ∧ owner L u=b+1 ∧ group L t=group L u then
        (xInt L D b t q.1-xInt L D b u q.1)*yInt D u q.2.1*zInt D t q.2.2
      else 0

def minor (L : Layout) (D : Data) (b : ℕ) (hr : 0<r) :
    Matrix (Fin (2*(m*m))) (Fin (2*(m*m))) ℤ :=
  fun i j => entry L D b ((rowCode m).symm i) (colAt D hr j)

def trace (D : Data) (n : ℕ) : List (Fin n × Fin n) :=
  List.ofFn fun i => (i,⟨(D.pivots[i.val]?.getD 0)%n,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def verified (L : Layout) (D : Data) (b r m : ℕ) (hr : 0<r) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix
    (minor (m:=m) L D b hr)) (trace D (2*(m*m)))

noncomputable def valuation (D : Data) : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ
  | .inl (.inl (g,i)) => (valueAt D.rx 2 g (i.val%2) : ℂ)
  | .inl (.inr (g,i)) => (valueAt D.sx 2 g (i.val%2) : ℂ)
  | .inr (t,.inl j) => yInt D t j
  | .inr (t,.inr j) => zInt D t j

theorem x_eval (L : Layout) (D : Data) (b : Fin s) (t : Fin r) (l : Fin 2) :
    eval (valuation (s:=s) (m:=m) D)
      (xp (block (s:=s)) (owner L) (group L) (fun t => (scale L t : ℂ)) t (first b l).val)=
        (xInt L D b.val t l : ℂ) := by
  have hb := (first b l).property
  have hmod : (first b l).val.val%2=l.val := by
    change (2*b.val+l.val)%2=l.val
    have H := l.isLt
    omega
  unfold xInt xp
  rw [hb]
  by_cases h₀ : owner L t=b.val
  · rw [if_pos h₀.symm,if_pos h₀]
    simp only [eval_X,valuation,hmod]
  · rw [if_neg (Ne.symm h₀),if_neg h₀]
    by_cases h₁ : owner L t=b.val+1
    · rw [if_pos h₁.symm,if_pos h₁]
      simp only [map_mul,eval_C,eval_X,valuation,hmod,Int.cast_mul]
    · rw [if_neg (Ne.symm h₁),if_neg h₁,map_zero,Int.cast_zero]

def rowCell (b : Fin s) : Row m ≃ LocalCell (block (s:=s)) b.val (Fin m) (Fin m) :=
  ActualLocalMatrixBridge.cellEquiv (block (s:=s)) b.val (first b) (Equiv.refl (Fin m))

def embedCol (b : Fin s) : Col r m → EqCol (Fin (2*s)) (Fin m) (Fin m) (Fin r)
  | .inl (t,.inl i) => .inl (t,.inl (first b i).val)
  | .inl (t,.inr j) => .inl (t,.inr j)
  | .inr q => .inr q

/-- Exact identity between a computable integer entry and an actual
column at the common polynomial specialization. -/
theorem entry_eq (L : Layout) (D : Data) (b : Fin s) (q : Row m) (c : Col r m) :
    (entry L D b.val q c : ℂ)=
      ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s)) (owner L) (group L)
        (fun t : Fin r => (scale L t : ℂ)) b.val).map (eval (valuation D)))
          (rowCell b q) (embedCol b c) := by
  classical
  have he (i j : Fin 2) : (first b i).val=(first b j).val ↔ i=j := by
    constructor
    · intro h
      exact (first b).injective (Subtype.ext h)
    · rintro rfl
      rfl
  simp only [Matrix.map_apply,localMatrix,eval_atom]
  rcases c with ⟨t,i|j|k⟩|⟨t,u⟩
  · simp [entry,embedCol,rowCell,ActualLocalMatrixBridge.cellEquiv,atom,he,
      yp,zp,valuation,Int.cast_mul]
  · simp [entry,embedCol,rowCell,ActualLocalMatrixBridge.cellEquiv,atom,
      x_eval,zp,valuation,Int.cast_mul]
  · simp [entry,embedCol,rowCell,ActualLocalMatrixBridge.cellEquiv,atom,
      x_eval,yp,valuation,Int.cast_mul]
  · simp [entry,embedCol,rowCell,ActualLocalMatrixBridge.cellEquiv,atom,
      x_eval,yp,zp,valuation,Int.cast_mul,Int.cast_sub]

/-- A checked modular minor supplies the full original local surjection. -/
theorem local_surj (L : Layout) (D : Data) (b : Fin s) (hr : 0<r)
    (h : verified L D b.val r m hr=true) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
        (owner L) (group L) (fun t : Fin r => (scale L t : ℂ)) b.val).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
    (owner L) (group L) (fun t : Fin r => (scale L t : ℂ)) b.val).map (eval (valuation D))
  let e := (rowCode m).symm.trans (rowCell (m:=m) b)
  let c (j : Fin (2*(m*m))) : EqCol (Fin (2*s)) (Fin m) (Fin m) (Fin r) :=
    embedCol b (colAt D hr j)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    (CompactElimination1009.complex_unit (minor (m:=m) L D b.val hr)
      (trace D (2*(m*m))) h)
  refine ⟨valuation D,?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin (2*(m*m)),if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  change M.mulVec (fun d => ∑ j : Fin (2*(m*m)),if c j=d then v j else 0) (e i)=T (e i)
  rw [TensorBorderGlue.mulVec_column_extension]
  have he (j : Fin (2*(m*m))) : M (e i) (c j)=
      (minor (m:=m) L D b.val hr i j : ℂ) :=
    (entry_eq L D b ((rowCode m).symm i) (colAt D hr j)).symm
  simp_rw [he]
  exact congrFun hv i

/-- All local certificates for one fixed group layout give the original
bounded integer witness. Independent local specializations are combined
by the existing common-polynomial theorem. -/
theorem bounded_of_certificates (s m r : ℕ) (hr : 0<r)
    (he : r=SquareWidthAnchors.expected (2*s) m)
    (L : Layout) (D : Fin s → Data)
    (h : ∀ b,verified L (D b) b.val r m hr=true) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  subst r
  apply GenericSquareGrowth.bounded_of_spans
  apply GroupedPolynomialAssembly.assemble s (block (s:=s)) (owner L) (group L)
    (fun t : Fin (SquareWidthAnchors.expected (2*s) m) => (scale L t : ℂ))
  · intro i
    unfold block
    have hi := i.isLt
    omega
  · intro b
    exact local_surj L (D b) b hr (h b)

#print axioms entry_eq
#print axioms local_surj
#print axioms bounded_of_certificates

end ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate
