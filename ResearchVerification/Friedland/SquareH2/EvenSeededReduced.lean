import ResearchVerification.Friedland.SquareH2.NumpyPCG64
import ResearchVerification.Friedland.SquareH2.EvenReducedCertificate

/-! Compact source form of the existing 35 normalized even exceptions.
The only stored data are the original block sizes, collision groups
and sparse pivot row exchanges. Coefficients are regenerated from the
original reduced.py seeds. The downstream checked literal matrix, not
the generator or external elimination, supplies the proof. -/

namespace ResearchVerification.Friedland.SquareH2.EvenSeededReduced

open EvenLiteralCertificate SquareWidthAnchors
open scoped Nat

structure Plan where
  a : ℕ
  m : ℕ
  r : ℕ
  ks : Array ℕ
  outgoing : Array (Array ℕ)
  swaps : Array (Array (ℕ × ℕ))

def sumNat (a : Array ℕ) : ℕ := a.foldl (·+·) 0

def beginAt (p : Plan) (i : ℕ) : ℕ :=
  (Array.range i).foldl (fun n j => n+(p.ks[j]?.getD 0)) 0

def incoming (p : Plan) (i : ℕ) : Array ℕ :=
  if i=0 then #[] else p.outgoing[i-1]?.getD #[]

def ownGroups (p : Plan) (i : ℕ) : Array ℕ :=
  let a := incoming p i
  a ++ Array.replicate ((p.ks[i]?.getD 0)-sumNat a) 1

def layout (p : Plan) : Layout := Id.run do
  let mut owners : Array ℕ := #[]
  let mut groups : Array ℕ := #[]
  let mut scales : Array ℤ := #[]
  for i in [:p.ks.size] do
    for g in ownGroups p i do
      let start := groups.size
      for j in [:g] do
        owners := owners.push i
        groups := groups.push start
        scales := scales.push (j:ℤ)
  return ⟨owners,groups,scales⟩

def ownLabels (p : Plan) (i : ℕ) : Array ℕ :=
  (Array.range (p.ks[i]?.getD 0)).map (fun j => beginAt p i+j)

def outgoingLabels (p : Plan) (i : ℕ) : Array ℕ :=
  (Array.range (sumNat (p.outgoing[i]?.getD #[]))).map
    (fun j => beginAt p (i+1)+j)

def externalLabels (p : Plan) (i : ℕ) : Array ℕ :=
  let own := ownLabels p i
  let out := outgoingLabels p i
  out ++ (Array.range p.r).filter (fun j => !(own.contains j) && !(out.contains j))

def swapCodes (a : Array ℕ) (sw : Array (ℕ × ℕ)) : Array ℕ :=
  sw.foldl (fun a xy =>
    let x := a[xy.1]?.getD 0
    let y := a[xy.2]?.getD 0
    (a.set! xy.1 y).set! xy.2 x) a

/-- Both radial arms, followed by the actual ordered outgoing differences.
Ordering agrees with the original reduced.py row assembly. -/
def equationCodes (p : Plan) (i : ℕ) : Array ℕ := Id.run do
  let ext := externalLabels p i
  let c := 2+2*p.m
  let mut eqs := (ext.map (fun t => t*c)) ++ (ext.map (fun t => t*c+1))
  let mut start := beginAt p (i+1)
  for g in p.outgoing[i]?.getD #[] do
    for j in [:g] do
      for l in [:g] do
        if j≠l then
          eqs := eqs.push (p.r*c+(start+j)*p.r+start+l)
    start := start+g
  return eqs

def makeData (p : Plan) (i : ℕ) : EvenReducedCertificate.ReducedData := Id.run do
  let k := p.ks[i]?.getD 0
  let og := ownGroups p i
  let out := p.outgoing[i]?.getD #[]
  let own := ownLabels p i
  let ext := externalLabels p i
  let seed := 2026120919+p.a*100003+p.m*97+i
  let (ts,rng) := NumpyPCG64.choice (NumpyPCG64.init seed) og.size
  let (y,rng) := NumpyPCG64.draw rng ((p.r-k)*p.m)
  let (z,rng) := NumpyPCG64.draw rng ((p.r-k)*p.m)
  let (w,_) := NumpyPCG64.draw rng (2*out.size)
  let mut rx : Array ℤ := Array.replicate (2*p.r) 0
  let mut sx : Array ℤ := Array.replicate (2*p.r) 0
  let mut yy : Array ℤ := Array.replicate (p.r*p.m) 0
  let mut zz : Array ℤ := Array.replicate (p.r*p.m) 0
  let mut slopes : Array ℕ := #[]
  let mut start := beginAt p i
  for j in [:og.size] do
    let g := og[j]?.getD 0
    let t := ts[j]?.getD 0
    rx := (rx.set! (2*start) 1).set! (2*start+1) (t:ℤ)
    slopes := slopes ++ Array.replicate g t
    start := start+g
  start := beginAt p (i+1)
  for j in [:out.size] do
    sx := (sx.set! (2*start) ((w[2*j]?.getD 0):ℤ)).set!
      (2*start+1) ((w[2*j+1]?.getD 0):ℤ)
    start := start+(out[j]?.getD 0)
  for j in [:own.size] do
    let t := own[j]?.getD 0
    yy := yy.set! (t*p.m+j) 1
    zz := zz.set! (t*p.m+j) 1
  for j in [:ext.size] do
    let t := ext[j]?.getD 0
    for l in [:p.m] do
      yy := yy.set! (t*p.m+l) ((y[j*p.m+l]?.getD 0):ℤ)
      zz := zz.set! (t*p.m+l) ((z[j*p.m+l]?.getD 0):ℤ)
  let mut coords : Array ℕ := #[]
  for j in [:p.m] do
    for l in [:p.m] do
      let q := j*p.m+l
      if j<k ∧ l<k ∧ (j=l ∨ slopes[j]?.getD 0≠slopes[l]?.getD 0) then
        pure ()
      else if j<k ∨ l<k then
        coords := coords.push (p.m*p.m+q)
      else
        coords := (coords.push q).push (p.m*p.m+q)
  let eqs := swapCodes (equationCodes p i) (p.swaps[i]?.getD #[])
  let cols := (Array.range coords.size).map (fun j => eqs[j]?.getD 0)
  return ⟨⟨rx,sx,yy,zz,cols,Array.range coords.size⟩,own,coords⟩

/-- No assumption on the random generator is required: each premise
is the original exact certificate checker on the generated factors. -/
theorem bounded_of_plan (s m r : ℕ) (hr : 0 < r) (hm : 0 < m)
    (he : r=expected (2*s) m) (p : Plan)
    (hN : ∀ i : Fin s,EvenReducedCertificate.normalized
      (layout p) (makeData p i.val) i.val r m hr)
    (hC : ∀ i : Fin s,EvenReducedCertificate.covers (r:=r) (m:=m)
      (layout p) (makeData p i.val) i.val hr hm)
    (hV : ∀ i : Fin s,EvenReducedCertificate.verified
      (layout p) (makeData p i.val) i.val r m hr hm=true) :
    BoundedSquare (2*s) m :=
  EvenReducedCertificate.bounded_of_certificates s m r hr hm he
    (layout p) (fun i => makeData p i.val) hN hC hV

#print axioms bounded_of_plan

end ResearchVerification.Friedland.SquareH2.EvenSeededReduced
