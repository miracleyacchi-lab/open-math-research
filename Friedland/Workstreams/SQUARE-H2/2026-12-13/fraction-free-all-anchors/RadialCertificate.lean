import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionFractionFreeRank
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRadialCertificateData

/-! Exact reconstruction of the first-factor and radial-border
minor checks for the reduced 231 templates. The unchecked certificate
data do not assert rank; only the verified check_zero implication does.
The entire 107-profile audit is not yet a Lean theorem. -/
namespace ResearchVerification.Friedland.SquareH2.RadialCertificate

open RadialCertificateData
open FractionFreeRank (F)
open scoped BigOperators

/-- Use the original LCG, retaining its final state for the next
template. Coordinate marks consume no draws. -/
def advance : ℕ → ℕ → ℕ
  | 0,s => s
  | n+1,s => advance n (FractionFreeRank.lcgNext s)

def drawBlock : ℕ → ℕ → Array ℕ → Array ℕ × ℕ
  | 0,s,v => (v,s)
  | n+1,s,v =>
    let t := FractionFreeRank.lcgNext s
    drawBlock n t (v.push ((t/256)%1009))

def start (p : Profile) : ℕ :=
  if p.coordinate then p.seed else advance (2*p.k*p.h) p.seed

def blockSize (p : Profile) : ℕ := p.a*(p.a+2*(p.h+2))
def pureLen (p : Profile) : ℕ := p.a+2*(p.h+2)

def coeff (p : Profile) (f : Array ℕ) (i j : ℕ) : ℤ :=
  f[i*pureLen p+j]?.getD 0

def longY (p : Profile) (f : Array ℕ) (i j : ℕ) : ℤ :=
  coeff p f i (p.a+j)

def longZ (p : Profile) (f : Array ℕ) (i j : ℕ) : ℤ :=
  coeff p f i (p.a+p.h+2+j)

def firstMatrix (p : Profile) (f : Array ℕ) :
    Matrix (Fin p.a) (Fin p.a) ℤ :=
  fun i j => coeff p f i.val j.val

def border (p : Profile) (f : Array ℕ) (i : Fin p.a) :
    Matrix (Fin (p.a-1)) (Fin (2*p.h+1)) ℤ :=
  fun t j =>
    let v := FractionFreeRank.other i.val t.val
    if j.val < p.h+1 then
      (FractionFreeRank.proj (longY p f) i.val v 0 *
        FractionFreeRank.proj (longZ p f) i.val v j.val)%1009
    else (FractionFreeRank.proj (longY p f) i.val v (j.val-p.h) *
        FractionFreeRank.proj (longZ p f) i.val v 0)%1009

def columnList (b mask : ℕ) : List ℕ :=
  (List.range b).filter (fun j => (mask/2^j)%2=1)

def digits (base n code : ℕ) : List ℕ :=
  (List.range n).map (fun j => (code/base^j)%base)

def chosen (p : Profile) (code : MinorCode) : List ℕ :=
  columnList (2*p.h+1) code.mask

def columnAt (p : Profile) (code : MinorCode) (j : Fin (chosen p code).length) :
    Fin (2*p.h+1) :=
  ⟨((chosen p code)[j.val]?.getD 0)%(2*p.h+1),Nat.mod_lt _ (by omega)⟩

def selected (p : Profile) (f : Array ℕ) (i : Fin p.a) (code : MinorCode) :
    Matrix (Fin (p.a-1)) (Fin (chosen p code).length) ℤ :=
  (border p f i).submatrix id (columnAt p code)

def rows {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) :
    List (FractionFreeRank.Row n) :=
  List.ofFn (fun i : Fin r => Vector.ofFn (A i))

def firstOK (p : Profile) (f : Array ℕ) (c : TemplateCode) : Bool :=
  FractionFreeRank.check p.a (rows (firstMatrix p f))
    (digits p.a p.a c.xTrace)

def privateOK (p : Profile) (f : Array ℕ) (i : Fin p.a) : Bool :=
  decide (longY p f i.val (FractionFreeRank.priv (longY p f) i.val)%1009≠0) &&
  decide (longZ p f i.val (FractionFreeRank.priv (longZ p f) i.val)%1009≠0)

def radialOK (p : Profile) (f : Array ℕ) (i : Fin p.a) (c : MinorCode) : Bool :=
  decide ((chosen p c).length=min (p.a-1) (2*p.h+1)) &&
  FractionFreeRank.check (chosen p c).length (rows (selected p f i c))
    (digits (p.a-1) (chosen p c).length c.trace)

def emptyMinor : MinorCode := ⟨0,0⟩
def minorAt (c : TemplateCode) (i : ℕ) : MinorCode :=
  c.radial[i]?.getD emptyMinor

def templateOK (p : Profile) (f : Array ℕ) (c : TemplateCode) : Bool :=
  decide (f.size=blockSize p) &&
  decide (c.radial.size=p.a) &&
  firstOK p f c &&
  (List.finRange p.a).all (fun i =>
    privateOK p f i && radialOK p f i (minorAt c i.val))

/-- Actual first-factor injectivity, not a claim about the entire
adapted local system. -/
theorem first_sound (p : Profile) (f : Array ℕ) (c : TemplateCode)
    (hc : firstOK p f c=true) (v : Fin p.a → F)
    (hv : ((firstMatrix p f).map (Int.castRingHom F)).mulVec v=0) : v=0 := by
  exact FractionFreeRank.matrix_kernel (firstMatrix p f) (digits p.a p.a c.xTrace)
    hc v hv

/-- The checked columns form an independent family of the required
size in the original projected border. No dense inverse is used. -/
theorem radial_sound (p : Profile) (f : Array ℕ) (i : Fin p.a)
    (c : MinorCode) (hc : radialOK p f i c=true) :
    (chosen p c).length=min (p.a-1) (2*p.h+1) ∧
    ∀ v : Fin (chosen p c).length → F,
      ((selected p f i c).map (Int.castRingHom F)).mulVec v=0 → v=0 := by
  obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hs,?_⟩
  intro v hv
  exact FractionFreeRank.matrix_kernel (selected p f i c)
    (digits (p.a-1) (chosen p c).length c.trace) hr v hv

theorem template_sound (p : Profile) (f : Array ℕ) (c : TemplateCode)
    (hc : templateOK p f c=true) :
    (∀ v : Fin p.a → F, ((firstMatrix p f).map (Int.castRingHom F)).mulVec v=0 → v=0) ∧
    (∀ i : Fin p.a, privateOK p f i=true ∧
      (chosen p (minorAt c i.val)).length=min (p.a-1) (2*p.h+1) ∧
      ∀ v : Fin (chosen p (minorAt c i.val)).length → F,
        ((selected p f i (minorAt c i.val)).map (Int.castRingHom F)).mulVec v=0 → v=0) := by
  unfold templateOK at hc
  obtain ⟨⟨⟨_,_⟩,hx⟩,hr⟩ := by
    simpa only [Bool.and_eq_true] using hc
  refine ⟨first_sound p f c hx,?_⟩
  intro i
  have H := List.all_eq_true.mp hr i (List.mem_finRange i)
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp H
  exact ⟨hp,radial_sound p f i (minorAt c i.val) hm⟩

/-- Sequential verification uses one generated factor array at a time. -/
def checkTemplates (p : Profile) : List TemplateCode → ℕ → Bool
  | [],_ => true
  | c::cs,s =>
    let (f,t) := drawBlock (blockSize p) s #[]
    templateOK p f c && checkTemplates p cs t

def profileOK (p : Profile) : Bool :=
  decide (0<p.templates.size) && checkTemplates p p.templates.toList (start p)

def actualProfile (i : ℕ) : Profile :=
  profiles[i]?.getD ⟨0,0,0,0,0,false,#[]⟩

/-- The following are bounded pilot checks. Do not assert the other
104 profiles are kernel-verified by these lemmas. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_0 : profileOK (actualProfile 0)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_6 : profileOK (actualProfile 6)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_55 : profileOK (actualProfile 55)=true := by
  decide +kernel

#print axioms first_sound
#print axioms radial_sound
#print axioms template_sound
#print axioms pilot_0
#print axioms pilot_6
#print axioms pilot_55
end ResearchVerification.Friedland.SquareH2.RadialCertificate
