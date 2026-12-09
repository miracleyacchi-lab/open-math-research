import ResearchVerification.Friedland.CompactModularElimination
import ResearchVerification.Friedland.SatelliteJetLift

/-! The literal finite jet template of the published uniform-satellite
proof. Integer dependencies have only 21 possible nonzero coefficients.
The selected augmented minor and its row-elimination trace are checked,
not a stored dense matrix or a claimed external rank. -/

namespace ResearchVerification.Friedland.SatelliteJetTemplates

open scoped BigOperators
open SatelliteJetLift

abbrev b (h j : ℕ) := h+2*j
abbrev c (h j e : ℕ) := b h j+e
abbrev r (t j : ℕ) := t+3*j
abbrev n (h j e : ℕ) := 3*(b h j*c h j e)

abbrev Row (h j e : ℕ) := Fin 3 × Fin (b h j) × Fin (c h j e)
abbrev Arm (h j e : ℕ) := Fin 3 ⊕ (Fin (b h j) ⊕ Fin (c h j e))
abbrev Own (h t j e : ℕ) := Fin (r t j) × Arm h j e
abbrev Orig (h t j e f p : ℕ) := Own h t j e ⊕ (Fin f ⊕ (Fin p × Fin 3))
abbrev Aug (h t j e f p : ℕ) := Orig h t j e f p ⊕ Fin (3*j)

structure Data (h t j e f p : ℕ) where
  x : Array ℤ
  y : Array ℤ
  z : Array ℤ
  dy : Array ℤ
  dz : Array ℤ
  py : Array ℤ
  pz : Array ℤ
  dep : Array ℤ

def get (A : Array ℤ) (w i k : ℕ) : ℤ := A[i*w+k]?.getD 0

def rowCode (h j e : ℕ) : Row h j e ≃ Fin (n h j e) :=
  ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def armCode (h j e : ℕ) : Arm h j e ≃ Fin (3+(b h j+c h j e)) :=
  ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def ownCode (h t j e : ℕ) :
    Own h t j e ≃ Fin (r t j*(3+(b h j+c h j e))) :=
  ((Equiv.refl (Fin (r t j))).prodCongr (armCode h j e)).trans finProdFinEquiv

def augCode (h t j e f p : ℕ) :
    Aug h t j e f p ≃
      Fin ((r t j*(3+(b h j+c h j e))+(f+p*3))+3*j) :=
  let extCode : Fin f ⊕ (Fin p × Fin 3) ≃ Fin (f+p*3) :=
    ((Equiv.refl (Fin f)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let origCode : Orig h t j e f p ≃ Fin (r t j*(3+(b h j+c h j e))+(f+p*3)) :=
    ((ownCode h t j e).sumCongr extCode).trans finSumFinEquiv
  (origCode.sumCongr (Equiv.refl (Fin (3*j)))).trans finSumFinEquiv

variable {h t j e f p : ℕ}

def X (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin 3) : ℤ :=
  get d.x 3 s.val i.val
def Y (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (b h j)) : ℤ :=
  get d.y (b h j) s.val i.val
def Z (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (c h j e)) : ℤ :=
  get d.z (c h j e) s.val i.val
def dY (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (b h j)) : ℤ :=
  get d.dy (b h j) s.val i.val
def dZ (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (c h j e)) : ℤ :=
  get d.dz (c h j e) s.val i.val

def A (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then Y d s q.2.1*Z d s q.2.2 else 0
  | .inl (s,.inr (.inl k)) => if k=q.2.1 then X d s q.1*Z d s q.2.2 else 0
  | .inl (s,.inr (.inr k)) => if k=q.2.2 then X d s q.1*Y d s q.2.1 else 0
  | .inr (.inl k) =>
    if q.2.1.val < h ∧ q.2.2.val < h ∧
      k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val then 1 else 0
  | .inr (.inr (s,i)) => if i=q.1 then
      get d.py (b h j) s.val q.2.1.val*get d.pz (c h j e) s.val q.2.2.val else 0

def B (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then dY d s q.2.1*Z d s q.2.2+Y d s q.2.1*dZ d s q.2.2 else 0
  | .inl (s,.inr (.inl k)) => if k=q.2.1 then X d s q.1*dZ d s q.2.2 else 0
  | .inl (s,.inr (.inr k)) => if k=q.2.2 then X d s q.1*dY d s q.2.1 else 0
  | .inr _ => 0

def D (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then dY d s q.2.1*dZ d s q.2.2 else 0
  | _ => 0

/-- Each dependency uses only the three actual marks of its satellite,
and at each mark only its three first-axis and four local long-axis
columns. This is the exact 21-column system in the paper. -/
def localCol (u : Fin (3*j)) (l : Fin 21) : Orig h t j e f p := by
  have hu := u.isLt
  have hl := l.isLt
  let s : Fin (r t j) := ⟨t+3*(u.val/3)+l.val/7,by dsimp [r]; omega⟩
  let k := l.val%7
  exact .inl (s,if hk : k < 3 then .inl ⟨k,hk⟩ else
    if hk' : k < 5 then
      .inr (.inl ⟨h+2*(u.val/3)+(k-3),by dsimp [b,k] at *; omega⟩)
    else .inr (.inr ⟨h+2*(u.val/3)+(k-5),by dsimp [b,c,k] at *; omega⟩))

def W (d : Data h t j e f p) : Matrix (Orig h t j e f p) (Fin (3*j)) ℤ :=
  fun i u => ∑ l : Fin 21, if localCol u l=i then get d.dep 21 u.val l.val else 0

def shortProd (M : Matrix (Row h j e) (Orig h t j e f p) ℤ)
    (d : Data h t j e f p) : Matrix (Row h j e) (Fin (3*j)) ℤ :=
  fun q u => ∑ l : Fin 21, M q (localCol u l)*get d.dep 21 u.val l.val

theorem product_eq (M : Matrix (Row h j e) (Orig h t j e f p) ℤ)
    (d : Data h t j e f p) : M*W d=shortProd M d := by
  ext q u
  simp only [Matrix.mul_apply,W,shortProd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_ite]

def aug (d : Data h t j e f p) : Matrix (Row h j e) (Aug h t j e f p) ℤ :=
  fun q u => u.elim (A d q) (shortProd (B d) d q)

def minor (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) :
    Matrix (Fin (n h j e)) (Fin (n h j e)) ℤ :=
  (aug d).submatrix (rowCode h j e).symm sel

def stage : Aug h t j e f p → ℕ
  | .inl (.inl _) => 0
  | .inr u => 1+u.val/3
  | .inl (.inr (.inl _)) => j+1
  | .inl (.inr (.inr (s,_))) => j+2+s.val

def expectedStage (j baseRank fillRank k : ℕ) : ℕ :=
  if k < baseRank then 0 else if k < baseRank+3*j then
    1+(k-baseRank)/3 else if k < baseRank+3*j+fillRank then j+1
    else j+2+(k-(baseRank+3*j+fillRank))/3

def StagesOK (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) : Prop :=
  ∀ k,stage (sel k)=expectedStage j baseRank fillRank k.val

def markAllowed (h t s k : ℕ) : Prop :=
  if s < t then if h=6 then k < h else k=s
  else h ≤ k ∧ (k-h)/2=(s-t)/3

/-- The saved factors are on precisely the marked singleton/general
anchor and width-two satellite supports, with perturbations only from
satellites into the anchor. -/
def Respects (d : Data h t j e f p) : Prop :=
  (∀ s k, ¬markAllowed h t s.val k.val → Y d s k=0) ∧
  (∀ s k, ¬markAllowed h t s.val k.val → Z d s k=0) ∧
  (∀ s k, s.val < t ∨ h ≤ k.val → dY d s k=0) ∧
  (∀ s k, s.val < t ∨ h ≤ k.val → dZ d s k=0) ∧
  (∀ s : Fin (r t j),∀ k : Fin (b h j),
    h ≠ 6 → s.val < t → k.val=s.val → Y d s k=1) ∧
  (∀ s : Fin (r t j),∀ k : Fin (c h j e),
    h ≠ 6 → s.val < t → k.val=s.val → Z d s k=1)

structure Verified (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) : Prop where
  support : Respects d
  stages : StagesOK sel baseRank fillRank
  dependency : A d*W d=0
  independent : IsUnit ((minor d sel).map (Int.castRingHom ℂ))

/-- The integer dependency check and compact elimination trace certify
the exact selected minor of the actual finite jet template. -/
theorem checked (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ)
    (trace : List (Fin (n h j e) × Fin (n h j e)))
    (hs : Respects d) (hstage : StagesOK sel baseRank fillRank)
    (hdep : ∀ q u,shortProd (A d) d q u=0)
    (hc : CompactModularElimination.check
      (CompactModularElimination.ofMatrix (minor d sel)) trace=true) :
    Verified d sel baseRank fillRank := by
  refine ⟨hs,hstage,?_,CompactModularElimination.complex_unit _ _ hc⟩
  rw [product_eq]
  ext q u
  exact hdep q u

/-- Use any independently kernel-proved unit certificate for the
same actual minor. The support, stages and exact integer dependency
checks remain mandatory. -/
theorem checked_of_unit (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) (hs : Respects d)
    (hstage : StagesOK sel baseRank fillRank)
    (hdep : ∀ q u,shortProd (A d) d q u=0)
    (hu : IsUnit ((minor d sel).map (Int.castRingHom ℂ))) :
    Verified d sel baseRank fillRank := by
  refine ⟨hs,hstage,?_,hu⟩
  rw [product_eq]
  ext q u
  exact hdep q u

/-- Every selected prefix is independent over the complex numbers.
The rank evidence is about the same selected columns of the full
actual augmented matrix, not new independent choices of factors. -/
theorem prefix_independent (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) (baseRank fillRank : ℕ)
    (hc : Verified d sel baseRank fillRank) (k : ℕ) (hk : k ≤ n h j e) :
    LinearIndependent ℂ (fun i : Fin k =>
      ((minor d sel).map (Int.castRingHom ℂ)).col (Fin.castLE hk i)) :=
  (Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr
    hc.independent)).comp (Fin.castLE hk) (by
      intro i k H
      apply Fin.ext
      exact congrArg (fun u : Fin (n h j e) => u.val) H)

/-- An exact certified template produces a genuine nonzero parameter
at which the original quadratic matrix spans. -/
theorem lift_verified (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) (baseRank fillRank : ℕ)
    (hc : Verified d sel baseRank fillRank) :
    ∃ eps : ℂ, eps ≠ 0 ∧ Function.Surjective
      ((quadratic ((A d).map (Int.castRingHom ℂ)) ((B d).map (Int.castRingHom ℂ))
        ((D d).map (Int.castRingHom ℂ))).map (MvPolynomial.eval (fun _ => eps))).mulVec := by
  classical
  let E := Int.castRingHom ℂ
  let a := (A d).map E
  let b₀ := (B d).map E
  let w := (W d).map E
  have hw : a*w=0 := by
    change (A d).map E*(W d).map E=0
    rw [← Matrix.map_mul,hc.dependency]
    ext i k
    simp [Matrix.map_apply]
  have hAug : (aug d).map E =
      Matrix.of (fun q (u : Aug h t j e f p) => u.elim (a q) ((b₀*w) q)) := by
    have hprod : b₀*w=(shortProd (B d) d).map E := by
      change (B d).map E*(W d).map E=_
      rw [← Matrix.map_mul,product_eq]
    rw [hprod]
    ext q u
    cases u <;> rfl
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hc.independent
  have hsurj : Function.Surjective ((aug d).map E).mulVec := by
    intro T
    obtain ⟨v,hv⟩ := hs (fun i => T ((rowCode h j e).symm i))
    refine ⟨fun u => ∑ i : Fin (n h j e), if sel i=u then v i else 0,?_⟩
    funext q
    rw [TensorBorderGlue.mulVec_column_extension]
    have H := congrFun hv (rowCode h j e q)
    simpa [minor,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.submatrix_apply,E] using H
  rw [hAug] at hsurj
  exact actual_quadratic_witness a b₀ ((D d).map E) w hw hsurj

#print axioms checked
#print axioms prefix_independent
#print axioms lift_verified

end ResearchVerification.Friedland.SatelliteJetTemplates
