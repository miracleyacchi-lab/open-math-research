import U2Relay
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
variable {a b c r : ℕ} (u : Relay.Plan a) (g i : Fin a) (j : Fin (u.h i))

/-- A minus relation with an early index travels through a plus relation
    two blocks ahead. All other minus relations use a free position. -/
def relay (e : j.val<u.v i) := (⟨j.val,lt_of_lt_of_le e (u.via i)⟩ : Fin (u.h (A i)))

def minusOut : u.Point → ℂ :=
  if i=g ∨ i=next59 g then
    if e : j.val<u.v i then positive (u.L (A i) (u.relay i j e)) (u.R (A i) (u.relay i j e))
    else Interpolate.unit (u.F (B i) j)
  else 0

def eqns : Matrix u.Link u.Point ℂ :=
  Matrix.of fun x =>
    let i := x.1
    let j := x.2.1
    if x.2.2 then negative (u.L i j) (u.R i j) - u.minusOut g i j
    else positive (u.L i j) (u.R i j) - Interpolate.unit (u.F (next59 i) j)

theorem fits : Fits u.links (u.eqns g) 1 := by
  constructor
  · rintro ⟨x,j⟩ t nt
    change u.blk t≠next59 x.1 at nt
    have ne : t≠u.F (next59 x.1) j := fun z => nt (congrArg u.blk z)
    change positive (u.L x.1 j) (u.R x.1 j) t - Interpolate.unit (u.F (next59 x.1) j) t = _
    rw [one_mul,Interpolate.unit,Pi.single_eq_of_ne ne,sub_zero]
    rfl
  rintro ⟨x,j⟩ hx k ne alt t nt
  change u.tag x=2 at hx
  change k≠(if u.tag x=2 then (if j.val<u.v x.1 then B x.1 else A x.1) else _) at ne
  change k=A x.1 ∨ k=B x.1 at alt
  rw [if_pos hx] at ne
  change negative (u.L x.1 j) (u.R x.1 j) t - u.minusOut g x.1 j t = _
  have z : u.minusOut g x.1 j t=0 := by
    unfold minusOut
    split
    · split
      next e =>
        rw [if_pos e] at ne
        have nt' : u.blk t≠A x.1 := (alt.resolve_right ne) ▸ nt
        have nL : t≠u.L (A x.1) (u.relay x.1 j e) := fun h => nt' (congrArg u.blk h)
        have nR : t≠u.R (A x.1) (u.relay x.1 j e) := fun h => nt' (congrArg u.blk h)
        simp [positive,Interpolate.unit,nL,nR]
      next e =>
        rw [if_neg e] at ne
        have nt' : u.blk t≠B x.1 := (alt.resolve_left ne) ▸ nt
        have nF : t≠u.F (B x.1) j := fun h => nt' (congrArg u.blk h)
        simp [Interpolate.unit,nF]
    rfl
  rw [one_mul,z,sub_zero]
  rfl

variable (f : u.Link → ℂ)
def value (i : Fin a) (j : ℕ) (t : Bool) : ℂ :=
  if hj : j<u.h i then f ⟨i,⟨j,hj⟩,t⟩ else 0

def fee (i : Fin a) (j : ℕ) : ℂ :=
  if j<u.v i then u.value f (A i) j false else 0

def freeVal (i : Fin a) (j : ℕ) : ℂ :=
  if i=A g then -u.value f (next59 g) j false
  else if i=B g then -u.value f g j false - u.value f g j true - u.fee f g j
  else if i=B (next59 g) then -u.value f (next59 g) j true - u.fee f (next59 g) j
  else 0

def sumVal := f ⟨i,j,false⟩ + u.freeVal g f (next59 i) j.val
def difVal := if i=g then -f ⟨i,j,false⟩ else if i=next59 g then 0 else f ⟨i,j,true⟩

def solution (x : u.Point) : ℂ :=
  Sum.elim (fun p =>
    let s := u.sumVal g x.1 p.1 f
    let d := u.difVal g x.1 p.1 f
    if p.2 then (s+d)/2 else (s-d)/2)
    (fun p => u.freeVal g f x.1 p.val) x.2

theorem onF (k : Fin a) : u.solution g f (u.F k j)=u.freeVal g f k j.val := rfl

theorem onPlus :
    ∑ t, positive (u.L i j) (u.R i j) t * u.solution g f t = u.sumVal g i j f := by
  simp [positive,Interpolate.unit,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]
  change (u.sumVal g i j f-u.difVal g i j f)/2 + (u.sumVal g i j f+u.difVal g i j f)/2=_
  ring

theorem onMinus :
    ∑ t, negative (u.L i j) (u.R i j) t * u.solution g f t = u.difVal g i j f := by
  simp [negative,Interpolate.unit,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul]
  change (u.sumVal g i j f+u.difVal g i j f)/2 - (u.sumVal g i j f-u.difVal g i j f)/2=_
  ring

end
end RectangularH3.U2Jan.Relay.Plan
