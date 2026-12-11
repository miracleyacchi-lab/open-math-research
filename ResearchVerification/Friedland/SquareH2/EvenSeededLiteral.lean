import ResearchVerification.Friedland.SquareH2.EvenSeededReduced
import ResearchVerification.Friedland.SquareH2.TransposeMinor1009

/-! Actual common-factor certificates in even-grouped-closure/literal.py.
Unlike the normalized reduced cases, all local blocks have the same
original Y,Z arrays. PCG64 is replayed once in the original order.
The selector is not trusted: the final exact integer minor is checked
in the orientation used by the original rank calculation. -/

namespace ResearchVerification.Friedland.SquareH2.EvenSeededLiteral

open Matrix MvPolynomial GroupedPolynomialAssembly EvenLiteralCertificate
open EvenSeededReduced
open scoped Nat

def factors (p : Plan) : Array Data := Id.run do
  let g := NumpyPCG64.init (2026120911+p.a*100003+p.m)
  let (y,g) := NumpyPCG64.draw g (p.r*p.m)
  let (z,g) := NumpyPCG64.draw g (p.r*p.m)
  let yy := y.map (fun (j : ℕ) => (j : ℤ))
  let zz := z.map (fun (j : ℕ) => (j : ℤ))
  let mut rng := g
  let mut data : Array Data := #[]
  for i in [:p.ks.size] do
    let og := ownGroups p i
    let out := p.outgoing[i]?.getD #[]
    let (ts,g') := NumpyPCG64.choice rng og.size
    let (w,g'') := NumpyPCG64.draw g' (2*out.size)
    rng := g''
    let mut rx : Array ℤ := Array.replicate (2*p.r) 0
    let mut sx : Array ℤ := Array.replicate (2*p.r) 0
    let mut start := beginAt p i
    for j in [:og.size] do
      rx := (rx.set! (2*start) 1).set! (2*start+1) ((ts[j]?.getD 0):ℤ)
      start := start+(og[j]?.getD 0)
    start := beginAt p (i+1)
    for j in [:out.size] do
      sx := (sx.set! (2*start) ((w[2*j]?.getD 0):ℤ)).set!
        (2*start+1) ((w[2*j+1]?.getD 0):ℤ)
      start := start+(out[j]?.getD 0)
    data := data.push ⟨rx,sx,yy,zz,#[],#[]⟩
  return data

/-- Original literal.py equation order: all radial arms, own long
arms in pairs, and actual ordered differences. -/
def literalCodes (p : Plan) (i : ℕ) : Array ℕ := Id.run do
  let c := 2+2*p.m
  let mut eqs : Array ℕ := #[]
  for t in [:p.r] do
    eqs := (eqs.push (t*c)).push (t*c+1)
  for t in ownLabels p i do
    for j in [:p.m] do
      eqs := (eqs.push (t*c+2+j)).push (t*c+2+p.m+j)
  let mut start := beginAt p (i+1)
  for g in p.outgoing[i]?.getD #[] do
    for j in [:g] do
      for l in [:g] do
        if j≠l then
          eqs := eqs.push (p.r*c+(start+j)*p.r+start+l)
    start := start+g
  return eqs

def colFromCode (r m : ℕ) (hr : 0<r) (c : ℕ) : Col r m :=
  (colCode r m).symm ⟨c%(r*(2+(m+m))+r*r),Nat.mod_lt _ (by positivity)⟩

def makeData (p : Plan) (i : ℕ) (hr : 0<p.r) (hm : 0<p.m) : Data :=
  let d := (factors p)[i]?.getD ⟨#[],#[],#[],#[],#[],#[]⟩
  let eqs := literalCodes p i
  let n := 2*(p.m*p.m)
  let A := eqs.map (fun c => (Array.range n).map (fun j =>
    entry (layout p) d i
      ((rowCode p.m).symm ⟨j%n,Nat.mod_lt _ (by positivity)⟩)
      (colFromCode p.r p.m hr c)))
  { d with columns:=TransposeMinor1009.select A eqs n, pivots:=Array.range n }

def verified (p : Plan) (i : ℕ) (hr : 0<p.r) (hm : 0<p.m) : Bool :=
  TransposeMinor1009.check
    (minor (m:=p.m) (layout p) (makeData p i hr hm) i hr)

/-- The checked transpose minor supplies the literal original local
polynomial matrix, at the original specialization. -/
theorem local_surj {s m r : ℕ} (L : Layout) (d : Data) (b : Fin s)
    (hr : 0<r)
    (h : TransposeMinor1009.check (minor (m:=m) L d b.val hr)=true) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
        (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
    (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map (eval (valuation d))
  let e := (rowCode m).symm.trans (rowCell b)
  let c (j : Fin (2*(m*m))) := embedCol b (colAt d hr j)
  have hs : Function.Surjective M.mulVec :=
    TransposeMinor1009.surjective M (minor (m:=m) L d b.val hr) e c
      (fun i j => (entry_eq L d b ((rowCode m).symm i) (colAt d hr j)).symm) h
  exact ⟨valuation d,hs⟩

theorem bounded_of_plan (s : ℕ) (p : Plan) (hr : 0<p.r) (hm : 0<p.m)
    (he : p.r=SquareWidthAnchors.expected (2*s) p.m)
    (h : ∀ b : Fin s,verified p b.val hr hm=true) :
    SquareWidthAnchors.BoundedSquare (2*s) p.m := by
  have H : ∀ b : Fin s, ∃ v : P (Fin (2*s)) (Fin p.m) (Fin p.m) (Fin p.r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin p.m) (C:=Fin p.m) (block (s:=s))
        (owner (layout p)) (group (layout p))
        (fun t : Fin p.r => (scale (layout p) t:ℂ)) b.val).map (eval v)).mulVec := by
    intro b
    exact local_surj (layout p) (makeData p b.val hr hm) b hr (h b)
  have Hb : ∀ i : Fin (2*s),block i<s := by
    intro i
    unfold block
    have hi := i.isLt
    omega
  have hs := GroupedPolynomialAssembly.assemble s (block (s:=s)) (owner (layout p))
    (group (layout p)) (fun t : Fin p.r => (scale (layout p) t:ℂ)) Hb H
  rw [he] at hs
  exact GenericSquareGrowth.bounded_of_spans _ _ hs

#print axioms local_surj
#print axioms bounded_of_plan

end ResearchVerification.Friedland.SquareH2.EvenSeededLiteral
