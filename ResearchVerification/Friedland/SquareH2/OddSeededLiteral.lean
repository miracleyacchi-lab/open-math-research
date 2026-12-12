import ResearchVerification.Friedland.SquareH2.EvenSeededLiteral
import ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization

/-! Direct port of the 11 retained literal odd exceptions in
odd-axis-complete-rank-strata, section 8. The original check.py seed,
draw order, group ownership, repeated receiver vectors and ordered
difference equations are preserved. No search for new factors occurs.
The selector is untrusted; the actual integer minor is kernel checked. -/
namespace ResearchVerification.Friedland.SquareH2.OddSeededLiteral

open Matrix MvPolynomial GroupedPolynomialAssembly
open EvenLiteralCertificate (Layout Data owner group scale valueAt)
open EvenSeededReduced (Plan beginAt ownGroups ownLabels layout)
open scoped Nat BigOperators

variable {d m r : ℕ}

def dim (i : ℕ) : ℕ := if i=0 then 3 else 2

/-- Exact original factor generation. Unlike the even generator the
first block consumes three random coordinates per receiver group,
after consuming the original slope draw even though it is not used
for the triple. All later draws retain the original PCG64 state. -/
def factors (p : Plan) : Array Data := Id.run do
  let g := NumpyPCG64.init (2026120907+p.a*100003+p.m)
  let (y,g) := NumpyPCG64.draw g (p.r*p.m)
  let (z,g) := NumpyPCG64.draw g (p.r*p.m)
  let yy := y.map (fun (j : ℕ) => (j : ℤ))
  let zz := z.map (fun (j : ℕ) => (j : ℤ))
  let mut rng := g
  let mut data : Array Data := #[]
  for i in [:p.ks.size] do
    let d := dim i
    let og := ownGroups p i
    let out := p.outgoing[i]?.getD #[]
    let (ts,g') := NumpyPCG64.choice rng og.size
    rng := g'
    let mut rx : Array ℤ := Array.replicate (d*p.r) 0
    let mut sx : Array ℤ := Array.replicate (d*p.r) 0
    let mut start := beginAt p i
    for j in [:og.size] do
      if i=0 then
        let (u,g'') := NumpyPCG64.draw rng 3
        rng := g''
        for l in [:3] do
          rx := rx.set! (d*start+l) ((u[l]?.getD 0):ℤ)
      else
        rx := (rx.set! (d*start) 1).set! (d*start+1) ((ts[j]?.getD 0):ℤ)
      start := start+(og[j]?.getD 0)
    start := beginAt p (i+1)
    for j in [:out.size] do
      let (u,g') := NumpyPCG64.draw rng d
      rng := g'
      for l in [:d] do
        sx := sx.set! (d*start+l) ((u[l]?.getD 0):ℤ)
      start := start+(out[j]?.getD 0)
    data := data.push ⟨rx,sx,yy,zz,#[],#[]⟩
  return data

def dataAt (p : Plan) (i : ℕ) : Data :=
  (factors p)[i]?.getD ⟨#[],#[],#[],#[],#[],#[]⟩

abbrev Row (d m : ℕ) := Fin d × Fin m × Fin m
abbrev Col (d m r : ℕ) := EqCol (Fin d) (Fin m) (Fin m) (Fin r)

def rowCode (d m : ℕ) : Row d m ≃ Fin (d*(m*m)) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def armCode (d m : ℕ) : (Fin d ⊕ (Fin m ⊕ Fin m)) ≃ Fin (d+(m+m)) :=
  ((Equiv.refl (Fin d)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def colCode (d m r : ℕ) : Col d m r ≃ Fin (r*(d+(m+m))+r*r) :=
  ((((Equiv.refl (Fin r)).prodCongr (armCode d m)).trans finProdFinEquiv).sumCongr
    finProdFinEquiv).trans finSumFinEquiv

def colFromCode (d m r : ℕ) (hr : 0 < r) (c : ℕ) : Col d m r :=
  (colCode d m r).symm ⟨c%(r*(d+(m+m))+r*r),Nat.mod_lt _ (by positivity)⟩

def xInt {d r : ℕ} (L : Layout) (D : Data) (b : ℕ) (t : Fin r) (i : Fin d) : ℤ :=
  if owner L t=b then valueAt D.rx d (group L t) i.val
  else if owner L t=b+1 then scale L t*valueAt D.sx d (group L t) i.val
  else 0

def yInt (D : Data) (t : Fin r) (j : Fin m) : ℤ := valueAt D.yy m t.val j.val
def zInt (D : Data) (t : Fin r) (j : Fin m) : ℤ := valueAt D.zz m t.val j.val

def entry (L : Layout) (D : Data) (b : ℕ) (q : Row d m) (c : Col d m r) : ℤ :=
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

/-- Literal row order of check.py: all radial equations, own long
arms in pairs, and ordered differences of actual outgoing labels. -/
def literalCodes (p : Plan) (i d : ℕ) : Array ℕ := Id.run do
  let c := d+2*p.m
  let mut eqs : Array ℕ := #[]
  for t in [:p.r] do
    for j in [:d] do
      eqs := eqs.push (t*c+j)
  for t in ownLabels p i do
    for j in [:p.m] do
      eqs := (eqs.push (t*c+d+j)).push (t*c+d+p.m+j)
  let mut start := beginAt p (i+1)
  for g in p.outgoing[i]?.getD #[] do
    for j in [:g] do
      for l in [:g] do
        if j≠l then
          eqs := eqs.push (p.r*c+(start+j)*p.r+start+l)
    start := start+g
  return eqs

def selected (p : Plan) (i d : ℕ) (hd : 0 < d) (hm : 0 < p.m) (hr : 0 < p.r) :
    Array ℕ :=
  let D := dataAt p i
  let eqs := literalCodes p i d
  let n := d*(p.m*p.m)
  let A := eqs.map (fun c => (Array.range n).map (fun j =>
    entry (layout p) D i
      ((rowCode d p.m).symm ⟨j%n,Nat.mod_lt _ (by positivity)⟩)
      (colFromCode d p.m p.r hr c)))
  TransposeMinor1009.select A eqs n

def column (p : Plan) (i d : ℕ) (hd : 0 < d) (hm : 0 < p.m) (hr : 0 < p.r)
    (j : Fin (d*(p.m*p.m))) : Col d p.m p.r :=
  colFromCode d p.m p.r hr ((selected p i d hd hm hr)[j.val]?.getD 0)

def minor (p : Plan) (i d : ℕ) (hd : 0 < d) (hm : 0 < p.m) (hr : 0 < p.r) :
    Matrix (Fin (d*(p.m*p.m))) (Fin (d*(p.m*p.m))) ℤ :=
  fun u j => entry (layout p) (dataAt p i) i ((rowCode d p.m).symm u)
    (column p i d hd hm hr j)

def verified (p : Plan) (i d : ℕ) (hd : 0 < d) (hm : 0 < p.m) (hr : 0 < p.r) : Bool :=
  TransposeMinor1009.check (minor p i d hd hm hr)

/-- Interpret the saved local receiver/sender arrays in the actual
first-coordinate fiber, with no new geometric degree of freedom. -/
noncomputable def valuation {I : Type} (block : I→ℕ) (b : ℕ)
    (e : Fin d ≃ {i : I // block i=b}) (D : Data) :
    P I (Fin m) (Fin m) (Fin r) ℕ → ℂ := by
  classical
  exact fun p => match p with
    | .inl (.inl (g,i)) => if h : block i=b then
        (valueAt D.rx d g (e.symm ⟨i,h⟩).val:ℂ) else 0
    | .inl (.inr (g,i)) => if h : block i=b then
        (valueAt D.sx d g (e.symm ⟨i,h⟩).val:ℂ) else 0
    | .inr (t,.inl j) => yInt D t j
    | .inr (t,.inr j) => zInt D t j

theorem x_eval {I : Type} (block : I→ℕ) (b : ℕ)
    (e : Fin d ≃ {i : I // block i=b}) (L : Layout) (D : Data)
    (t : Fin r) (l : Fin d) :
    eval (valuation (m:=m) (r:=r) block b e D)
      (xp block (owner L) (group L) (fun t => (scale L t:ℂ)) t (e l).val)=
        (xInt L D b t l:ℂ) := by
  classical
  have hb := (e l).property
  unfold xInt xp
  rw [hb]
  by_cases h₀ : owner L t=b
  · rw [if_pos h₀.symm,if_pos h₀]
    simp [valuation,hb]
  · rw [if_neg (Ne.symm h₀),if_neg h₀]
    by_cases h₁ : owner L t=b+1
    · rw [if_pos h₁.symm,if_pos h₁]
      simp [valuation,hb,Int.cast_mul]
    · rw [if_neg (Ne.symm h₁),if_neg h₁,map_zero,Int.cast_zero]

def rowCell {I : Type} (block : I→ℕ) (b : ℕ)
    (e : Fin d ≃ {i : I // block i=b}) :
    Row d m ≃ LocalCell block b (Fin m) (Fin m) :=
  ActualLocalMatrixBridge.cellEquiv block b e (Equiv.refl (Fin m))

def embedCol {I : Type} (block : I→ℕ) (b : ℕ)
    (e : Fin d ≃ {i : I // block i=b}) :
    Col d m r → EqCol I (Fin m) (Fin m) (Fin r)
  | .inl (t,.inl i) => .inl (t,.inl (e i).val)
  | .inl (t,.inr j) => .inl (t,.inr j)
  | .inr q => .inr q

theorem entry_eq {I : Type} [Fintype I] [DecidableEq I]
    (block : I→ℕ) (b : ℕ) (e : Fin d ≃ {i : I // block i=b})
    (L : Layout) (D : Data) (q : Row d m) (c : Col d m r) :
    (entry L D b q c:ℂ)=
      ((localMatrix (J:=Fin m) (C:=Fin m) block (owner L) (group L)
        (fun t : Fin r => (scale L t:ℂ)) b).map (eval (valuation block b e D)))
          (rowCell block b e q) (embedCol block b e c) := by
  classical
  have he (i j : Fin d) : (e i).val=(e j).val ↔ i=j := by
    constructor
    · intro H
      exact e.injective (Subtype.ext H)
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

/-- Reuse the exact transpose-minor soundness theorem at any actual
fiber, including the triple. No unverified rank statement is used. -/
theorem local_surj {I : Type} [Fintype I] [DecidableEq I]
    (p : Plan) (i d : ℕ) (hd : 0 < d) (hm : 0 < p.m) (hr : 0 < p.r)
    (block : I→ℕ) (e : Fin d ≃ {j : I // block j=i})
    (h : verified p i d hd hm hr=true) :
    ∃ v : P I (Fin p.m) (Fin p.m) (Fin p.r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin p.m) (C:=Fin p.m) block
        (owner (layout p)) (group (layout p))
        (fun t : Fin p.r => (scale (layout p) t:ℂ)) i).map (eval v)).mulVec := by
  classical
  let D := dataAt p i
  let M := (localMatrix (J:=Fin p.m) (C:=Fin p.m) block
    (owner (layout p)) (group (layout p))
    (fun t : Fin p.r => (scale (layout p) t:ℂ)) i).map
      (eval (valuation block i e D))
  let er := (rowCode d p.m).symm.trans (rowCell block i e)
  let ec (j : Fin (d*(p.m*p.m))) := embedCol block i e (column p i d hd hm hr j)
  have hs : Function.Surjective M.mulVec :=
    TransposeMinor1009.surjective M (minor p i d hd hm hr) er ec
      (fun u j => (entry_eq block i e (layout p) D
        ((rowCode d p.m).symm u) (column p i d hd hm hr j)).symm) h
  exact ⟨valuation block i e D,hs⟩

theorem bounded_of_plan (s : ℕ) (p : Plan) (hs : 1 ≤ s) (hm : 0 < p.m) (hr : 0 < p.r)
    (he : p.r=SquareWidthAnchors.expected (2*s+1) p.m)
    (h0 : verified p 0 3 (by decide) hm hr=true)
    (hp : ∀ i : Fin s,0 < i.val → verified p i.val 2 (by decide) hm hr=true) :
    SquareWidthAnchors.BoundedSquare (2*s+1) p.m := by
  classical
  let b := OddPairScheduleRealization.block (s:=s)
  have hlocal (i : Fin s) :
      ∃ v : P (Fin (2*s+1)) (Fin p.m) (Fin p.m) (Fin p.r) ℕ → ℂ,
        Function.Surjective ((localMatrix (J:=Fin p.m) (C:=Fin p.m) b
          (owner (layout p)) (group (layout p))
          (fun t : Fin p.r => (scale (layout p) t:ℂ)) i.val).map (eval v)).mulVec := by
    by_cases hi : 0 < i.val
    · exact local_surj p i.val 2 (by decide) hm hr b
        (OddPairScheduleRealization.pair i hi) (hp i hi)
    · have hz : i.val=0 := by omega
      rw [hz]
      exact local_surj p 0 3 (by decide) hm hr b
        (OddPairScheduleRealization.head hs) h0
  have H := GroupedPolynomialAssembly.assemble s b (owner (layout p))
    (group (layout p)) (fun t : Fin p.r => (scale (layout p) t:ℂ))
    (OddPairScheduleRealization.block_lt hs) hlocal
  rw [he] at H
  exact GenericSquareGrowth.bounded_of_spans _ _ H

#print axioms entry_eq
#print axioms local_surj
#print axioms bounded_of_plan

end ResearchVerification.Friedland.SquareH2.OddSeededLiteral
