import ResearchVerification.Friedland.GroupedCollisionGlue

/-! Exact ordinary cross templates of the uniform-satellite-overmark
proof (2026-12-08, certify.py, blob
2da4a9dbb647daa587ffff2d8624bb25261f9e9e).
All columns are the actual left, right, or first-only tangent arms.
Every template is square at saturation, so full column independence
also certifies each earlier prefix. -/

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

open GroupedCollisionGlue
open scoped BigOperators

abbrev Row (b c : ℕ) := Fin 3 × Fin b × Fin c
abbrev Col (b c r s e : ℕ) :=
  (Fin r × Fin c) ⊕ ((Fin s × Fin b) ⊕ (Fin e × Fin 3))

structure Data (b c r s e : ℕ) where
  rx : Array ℤ
  ry : Array ℤ
  sx : Array ℤ
  sz : Array ℤ
  py : Array ℤ
  pz : Array ℤ

def entry (v : Array ℤ) (w t j : ℕ) : ℤ :=
  v[t*w+j]?.getD 0

def matrix {b c r s e : ℕ} (d : Data b c r s e) :
    Matrix (Row b c) (Col b c r s e) ℤ :=
  fun q v => match v with
  | .inl (t,l) =>
    if l=q.2.2 then entry d.rx 3 t.val q.1.val*entry d.ry b t.val q.2.1.val else 0
  | .inr (.inl (t,l)) =>
    if l=q.2.1 then entry d.sx 3 t.val q.1.val*entry d.sz c t.val q.2.2.val else 0
  | .inr (.inr (t,l)) =>
    if l=q.1 then entry d.py b t.val q.2.1.val*entry d.pz c t.val q.2.2.val else 0

/-- Explicit finite row equivalence used to split exact literal
matrix-inverse checks into independent row propositions. -/
def rowCode (b c : ℕ) : Row b c ≃ Fin (3*(b*c)) :=
  ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def rowIndex {b c : ℕ} (q : Row b c) : ℕ :=
  q.1.val*b*c+q.2.1.val*c+q.2.2.val

def colIndex {b c r s e : ℕ} : Col b c r s e → ℕ
  | .inl (t,l) => t.val*c+l.val
  | .inr (.inl (t,l)) => r*c+t.val*b+l.val
  | .inr (.inr (t,l)) => r*c+s*b+3*t.val+l.val

def inverse {b c r s e : ℕ} (v : Array ℤ) :
    Matrix (Col b c r s e) (Row b c) ℤ :=
  fun i j => entry v (3*b*c) (colIndex i) (rowIndex j)

/-- Explicit column enumeration, including empty marked families. -/
def colCode (b c r s e : ℕ) :
    Col b c r s e ≃ Fin (r*c+(s*b+e*3)) :=
  let tail : (Fin s × Fin b) ⊕ (Fin e × Fin 3) ≃ Fin (s*b+e*3) :=
    (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv
  (finProdFinEquiv.sumCongr tail).trans finSumFinEquiv

/-- Direct finite recursion for exact integer sums. This avoids
reducing a large dependent Fintype enumeration in a literal proof. -/
def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0+sumFin n (fun i => f i.succ)

theorem sumFin_eq (n : ℕ) (f : Fin n → ℤ) :
    sumFin n f=∑ i,f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin,Fin.sum_univ_succ,ih]

def productFin {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (i j : Fin (3*(b*c))) : ℤ :=
  sumFin (r*c+(s*b+e*3)) (fun k =>
    matrix d ((rowCode b c).symm i) ((colCode b c r s e).symm k)*
      inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v
        ((colCode b c r s e).symm k) ((rowCode b c).symm j))

/-- The recursive computation is exactly the original matrix product. -/
theorem productFin_eq {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (i j : Row b c) :
    productFin d v (rowCode b c i) (rowCode b c j)=
      (matrix d*inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v) i j := by
  rw [productFin,sumFin_eq,Matrix.mul_apply]
  simp only [Equiv.symm_apply_apply]
  exact (colCode b c r s e).symm.sum_comp (fun k =>
    matrix d i k*inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v k j)

def supports (kind t j : ℕ) : Bool :=
  if kind=0 then j==t else if kind=1 then j/2==t/3 else true

/-- The saved own marks have exactly the original permitted support:
singleton (0), width-two satellite (1), or general/unmarked (2). -/
def respects {b c r s e : ℕ} (kr ks : ℕ) (d : Data b c r s e) : Prop :=
  (∀ (t : Fin r) (j : Fin b), supports kr t.val j.val=false →
    entry d.ry b t.val j.val=0) ∧
  (∀ (t : Fin s) (j : Fin c), supports ks t.val j.val=false →
    entry d.sz c t.val j.val=0)

def FullBasis {b c r s e : ℕ} (d : Data b c r s e) : Prop :=
  Function.Surjective ((matrix d).map (Int.castRingHom ℂ)).mulVec ∧
    LinearIndependent ℂ ((matrix d).map (Int.castRingHom ℂ)).col

/-- The actual integer columns have a right inverse modulo 101.
Since the template is square, they are a basis over C.
No untrusted computation is an assumption of a closed certificate. -/
theorem checked {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (hcard : r*c+s*b+3*e=3*b*c)
    (h : ∀ i j : Row b c,
      (((matrix d * inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v : Matrix (Row b c) (Row b c) ℤ) i j : ℤ) : ZMod 101)=
        if i=j then 1 else 0) :
    FullBasis d := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hmod : (matrix d).map (Int.castRingHom (ZMod 101)) *
      (inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v).map
        (Int.castRingHom (ZMod 101))=1 := by
    rw [← Matrix.map_mul]
    ext i j
    simpa [Matrix.map_apply,Matrix.one_apply] using h i j
  let M := (matrix d).map (Int.castRingHom ℂ)
  have hs : Function.Surjective M.mulVec :=
    modular_right_inverse_lift 101 (matrix d) (inverse v) hmod
  have hd : Module.finrank ℂ (Col b c r s e → ℂ)=
      Module.finrank ℂ (Row b c → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin]
    calc
      _ = r*c+s*b+3*e := by ring
      _ = 3*b*c := hcard
      _ = _ := by ring
  have hi : Function.Injective M.mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f:=M.mulVecLin)).mpr hs
  exact ⟨hs,Matrix.mulVec_injective_iff.mp hi⟩

/-- Retaining a prefix of the external marks retains the actual columns,
not an independently chosen rank-one family. -/
def prefixEmbedding (b c r s e l : ℕ) (hle : l ≤ e) :
    Col b c r s l ↪ Col b c r s e where
  toFun
    | .inl x => .inl x
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr (t,i)) => .inr (.inr (Fin.castLE hle t,i))
  inj' := by
    intro x y h
    rcases x with x|x|⟨t,i⟩ <;> rcases y with y|y|⟨u,j⟩ <;> simp_all

def prefixData {b c r s e : ℕ} (d : Data b c r s e) (l : ℕ) :
    Data b c r s l :=
  ⟨d.rx,d.ry,d.sx,d.sz,d.py,d.pz⟩

theorem prefix_eq {b c r s e l : ℕ} (d : Data b c r s e) (hle : l ≤ e) :
    matrix (prefixData d l) =
      (matrix d).submatrix id (prefixEmbedding b c r s e l hle) := by
  ext q j
  rcases j with ⟨t,j⟩|⟨t,j⟩|⟨t,j⟩ <;> rfl

/-- Every earlier prefix has all of its actual columns independent.
At saturation the entire row space is spanned. -/
theorem prefix_independent {b c r s e l : ℕ} (d : Data b c r s e)
    (h : FullBasis d) (hle : l ≤ e) :
    LinearIndependent ℂ ((matrix (prefixData d l)).map (Int.castRingHom ℂ)).col := by
  have H := h.2.comp (prefixEmbedding b c r s e l hle)
    (prefixEmbedding b c r s e l hle).injective
  convert H using 1
  funext j q
  rw [prefix_eq d hle]
  rfl

theorem prefix_rank {b c r s e l : ℕ} (d : Data b c r s e)
    (h : FullBasis d) (hle : l ≤ e) :
    ((matrix (prefixData d l)).map (Int.castRingHom ℂ)).rank=r*c+s*b+3*l := by
  have H := prefix_independent d h hle
  let A := (matrix (prefixData d l)).map (Int.castRingHom ℂ)
  have H' : LinearIndependent ℂ A.transpose.row := H
  have hr := H'.rank_matrix
  rw [Matrix.rank_transpose] at hr
  change A.rank=_
  rw [hr]
  simp only [Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

#print axioms prefix_rank


#print axioms productFin_eq
#print axioms checked

end ResearchVerification.Friedland.SatelliteCrossCertificates
