import ProjectiveAdjugate

/-! A single polynomial differential family, with one determinant
denominator for frame, genuine owner and gauge directions. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K R I W T V : Type*} [Fintype I] [DecidableEq I] [Fintype W]
  [Field K] [CommRing R]

/-- The symbol V indexes all actual first-order velocity choices. The
chart G, quotient selector and recorded domain E are shared by them. -/
structure ChartDirections (R I W T V : Type*) where
  basis : Matrix I I R
  selector : Matrix W I R
  domain : Matrix I T R
  frame : V → Matrix W W R
  owner : V → Matrix I I R
  gauge : V → Matrix I I R

def ChartDirections.map {S : Type*} [CommRing S]
    (p : ChartDirections R I W T V) (f : R →+* S) : ChartDirections S I W T V :=
  ⟨p.basis.map f,p.selector.map f,p.domain.map f,
   fun u => (p.frame u).map f,fun u => (p.owner u).map f,fun u => (p.gauge u).map f⟩

def actualDirection (p : ChartDirections R I W T V) (J : Matrix I I R) (v : V) :
    Matrix W T R :=
  let Q := p.selector*J
  (p.frame v*Q - Q*p.owner v*J + Q*p.gauge v)*p.domain

def clearedDirection (p : ChartDirections R I W T V) (v : V) : Matrix W T R :=
  let B := p.basis
  let Qn := quotientNumerator p.selector B
  (B.det • (p.frame v*Qn) - Qn*p.owner v*B.adjugate + B.det • (Qn*p.gauge v))*p.domain

theorem cleared_actual (p : ChartDirections K I W T V) (J : Matrix I I K)
    (h : p.basis*J=1) (u : V) :
    clearedDirection p u = p.basis.det^2 • actualDirection p J u := by
  have ha : p.basis.adjugate = p.basis.det • J := by
    simpa [quotientNumerator] using numerator_spec (1 : Matrix I I K) p.basis J h
  dsimp only [clearedDirection,actualDirection]
  rw [numerator_spec _ _ J h,ha]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_two]
  rw [← smul_sub,← smul_add,Matrix.smul_mul]

theorem map_scalar {S A B : Type*} [CommRing S] (f : R→+* S)
    (a : R) (M : Matrix A B R) : (a • M).map f = f a • M.map f := by
  ext i j
  exact map_mul f a (M i j)

theorem cleared_map {S : Type*} [CommRing S] (p : ChartDirections R I W T V)
    (f : R →+* S) (u : V) :
    (clearedDirection p u).map f = clearedDirection (p.map f) u := by
  have hd : f p.basis.det = (p.basis.map f).det := RingHom.map_det f _
  have ha : p.basis.adjugate.map f = (p.basis.map f).adjugate := RingHom.map_adjugate f _
  dsimp only [clearedDirection,ChartDirections.map,quotientNumerator]
  simp only [Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),
    Matrix.map_mul,map_scalar,ha,hd]

/-- Record coefficient matrix of the honest, cleared derivative. -/
def clearedMatrix (p : ChartDirections R I W T V) : Matrix (W×T) V R :=
  of fun t v => clearedDirection p v t.1 t.2

def actualMatrix (p : ChartDirections R I W T V) (J : Matrix I I R) :
    Matrix (W×T) V R := of fun t v => actualDirection p J v t.1 t.2

theorem cleared_matrix (p : ChartDirections K I W T V) (J : Matrix I I K)
    (h : p.basis*J=1) :
    clearedMatrix p = p.basis.det^2 • actualMatrix p J := by
  ext ⟨w,t⟩ v
  exact congrFun (congrFun (cleared_actual p J h v) w) t

theorem cleared_matrix_map {S : Type*} [CommRing S]
    (p : ChartDirections R I W T V) (f : R →+* S) :
    (clearedMatrix p).map f = clearedMatrix (p.map f) := by
  ext ⟨w,t⟩ v
  exact congrFun (congrFun (cleared_map p f v) w) t

#print axioms cleared_actual
#print axioms cleared_matrix_map
end
end RectangularH3.Projective
