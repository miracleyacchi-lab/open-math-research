import ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

/-! Original 13-slice torus stacking construction, at the fixed
specialization epsilon=11. The original first head and coordinate
marks are copied literally. All scaled coefficients are reduced
modulo 1009*1013, preserving both exact modular tests. No search,
no padded global factor table and no giant powers are stored.
The original local/stack/cross soundness checks are still required. -/
namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open HeadCoreFactorPort

def base : Data := {
  marks := #[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,1,0,0]
  pure := #[845,733,888,799,915,1,845,62,794,53,473,30,741,1,161,820,808,697,828,19,385,1,338,125,828,869,357,817,782,83,609,814,
  915,515,576,945,466,660,645,917,627,365,1,17,397,308,832,409,635,959,1,593,862,976,2,783,187,934,484,275,991,419,42,570,
  125,102,251,549,92,841,563,1,411,382,10,666,124,777,806,1,942,971,155,418,747,703,560,58,158,165,889,932,292,353,421,442,
  958,538,379,66,1,64,303,337,300,675,645,527,1,128,840,901,654,200,573,910,530,994,141,420,172,92,261,352,512,243,932,865,
  292,1,281,477,184,1003,605,793,429,1,703,850,497,132,848,919,51,12,817,838,302,445,277,742,875,576,174,977,731,513,1,527,
  595,11,740,419,19,286,1,604,22,370,66,85,241,811,619,246,95,2,364,615,6,424,934,446,791,444,805,1,708,507,652,561,
  879,374,956,1,788,94,795,167,694,627,343,795,974,931,895,961,891,974,472,750,53,578,184,921,1,348,933,653,187,34,557,982,
  1,478,625,954,39,557,230,373,522,30,307,815,220,212,981,271,373,779,286,651,927,1,129,416,80,386,688,840,808,1,27,130,
  46,724,521,731,852,426,859,277,609,474,754,143,709,580,121,447,373,963,1,372,455,587,883,720,198,274,1,251,162,294,4,428,
  539,365,577,998,30,341,311,23,319,471,139,299,951,429,843,1,216,701,211,548,809,302,422,1,390,791,120,884,644,413,394,914,
  400,475,741,352,533,132,241,813,238,80,941,464,1,925,494,115,937,821,953,240,1,74,183,146,963,83,182,598,210,901,973,71,
  621,495,673,374,534,295,568,45,156,1,165,353,351,595,494,312,357,1,951,78,519,0,522,725,381] }

def modulus : ℕ := 1022117

/-- Repeated squaring with fixed finite fuel. The result is just a
coefficient generator; its correctness is not assumed by the checker. -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel+1, v, n, acc =>
    if n=0 then acc else
      modPowAux fuel ((v*v)%modulus) (n/2)
        (if n%2=1 then (acc*v)%modulus else acc)

def power (e : ℕ) : ℕ := modPowAux 32 11 e 1

/-- The paper's weights 36*i+6*j+l arise from the three actual
diagonal transformations. The two head coordinates are unchanged.
Each fixed coordinate mark is kept in its original representative. -/
def exponent (b u : ℕ) : ℕ :=
  if u<13 then b*36*u
  else if 15≤u ∧ u<21 then b*6*(u-15)
  else if 23≤u then b*(u-23)
  else 0

def data : Data := Id.run do
  let mut pure : Array ℤ := #[]
  for b in [:126] do
    for t in [:13] do
      for u in [:29] do
        let v := base.pure[t*29+u]?.getD 0
        pure := pure.push ((v*(power (exponent b u):ℤ))%(modulus:ℤ))
  return ⟨base.marks,pure⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local_checked (b : Fin 126) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=4) data b) (by decide)=true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=13) (q:=126) (h:=6) (k:=4) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cross_checked : ∀ b c : Fin 126, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data b c)=true := by
  intro b
  fin_cases b <;> decide +kernel

theorem square : SquareWidthAnchors.BoundedSquare 13 258 :=
  HeadCoreFactorPort.bounded 13 258 126 6 4 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square

end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
