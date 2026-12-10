import Mathlib

/-! Executable reconstruction of the original NumPy 2.3.5 PCG64
integer witnesses. This generator is NOT a trusted proof oracle:
only the existing exact modular minor checker can accept a witness.
For the original reduced.py seeds (one 32-bit entropy word), the
SeedSequence pool, PCG64 transition and bounded uint32 draws reproduce
the recorded data. Rejection fuel is finite; a fallback value cannot
make the downstream soundness theorem unsound. -/

namespace ResearchVerification.Friedland.SquareH2.NumpyPCG64

def two32 : ℕ := 4294967296
def two64 : ℕ := 18446744073709551616
def two128 : ℕ := 340282366920938463463374607431768211456
def multiplier : ℕ := 47026247687942121848144207491837523525

def mixHash (v h : ℕ) : ℕ × ℕ :=
  let h' := h * 0x931e8875 % two32
  let x := (Nat.xor v h) * h' % two32
  (Nat.xor x (x / 65536),h')

def mix (x y : ℕ) : ℕ :=
  let z := ((0xca01f9dd*x)%two32+two32-(0x4973f715*y)%two32)%two32
  Nat.xor z (z / 65536)

def pool (seed : ℕ) : Array ℕ := Id.run do
  let mut h := 0x43b0d7e5
  let mut p : Array ℕ := #[]
  for i in [:4] do
    let (v,h') := mixHash (if i=0 then seed%two32 else 0) h
    p := p.push v
    h := h'
  for i in [:4] do
    for j in [:4] do
      if i≠j then
        let (v,h') := mixHash (p[i]?.getD 0) h
        h := h'
        p := p.set! j (mix (p[j]?.getD 0) v)
  return p

def seedWords (seed : ℕ) : Array ℕ := Id.run do
  let p := pool seed
  let mut h := 0x8b51f9dd
  let mut a : Array ℕ := #[]
  for i in [:8] do
    let x := Nat.xor (p[i%4]?.getD 0) h
    h := h*0x58f38ded%two32
    let v := x*h%two32
    a := a.push (Nat.xor v (v/65536))
  return (Array.range 4).map fun i =>
    (a[2*i]?.getD 0)+two32*(a[2*i+1]?.getD 0)

structure RNG where
  state : ℕ
  inc : ℕ
  cache : Option ℕ

def init (seed : ℕ) : RNG :=
  let w := seedWords seed
  let v := (w[0]?.getD 0)*two64+(w[1]?.getD 0)
  let i := (2*((w[2]?.getD 0)*two64+(w[3]?.getD 0))+1)%two128
  ⟨((i+v)*multiplier+i)%two128,i,none⟩

def raw64 (g : RNG) : ℕ × RNG :=
  let x := (g.state*multiplier+g.inc)%two128
  let u := Nat.xor (x/two64) x % two64
  let rot := x / 5316911983139663491615228241121378304
  let y := (u/2^rot+u*2^((64-rot)%64))%two64
  -- For rot=0 the two summands would duplicate u; rotation is identity.
  (if rot=0 then u else y,{g with state:=x})

def raw32 (g : RNG) : ℕ × RNG :=
  match g.cache with
  | some x => (x,{g with cache:=none})
  | none =>
    let (x,g') := raw64 g
    (x%two32,{g' with cache:=some (x/two32)})

def boundedAux (n : ℕ) : ℕ → RNG → ℕ × RNG
  | 0,g => (0,g)
  | fuel+1,g =>
    let (x,g') := raw32 g
    let z := x*n
    if z%two32 < (two32-n)%n then boundedAux n fuel g'
    else (z/two32,g')

def bounded (g : RNG) (n : ℕ) : ℕ × RNG := boundedAux n 64 g

def draw (g : RNG) (n : ℕ) : Array ℕ × RNG := Id.run do
  let mut h := g
  let mut a : Array ℕ := #[]
  for _ in [:n] do
    let (v,h') := bounded h 996
    a := a.push (v+1)
    h := h'
  return (a,h)

/-- Original Floyd sampling and bounded Fisher-Yates shuffle for
choice(1..996,k,replace=False), in the applicable NumPy branch. -/
def choice (g : RNG) (k : ℕ) : Array ℕ × RNG := Id.run do
  let mut h := g
  let mut a : Array ℕ := #[]
  for j in [:k] do
    let i := 996-k+j
    let (v,h') := bounded h (i+1)
    h := h'
    a := a.push (if a.contains v then i else v)
  for j in [:k-1] do
    let i := k-1-j
    let (v,h') := bounded h (i+1)
    h := h'
    let x := a[i]?.getD 0
    let y := a[v]?.getD 0
    a := (a.set! i y).set! v x
  return (a.map (·+1),h)

end ResearchVerification.Friedland.SquareH2.NumpyPCG64
