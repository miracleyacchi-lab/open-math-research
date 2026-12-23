import EvenDivisorMarkedMoment1302
namespace RectangularH3.EvenDivisor

/-- V24 §6.160: on a two-dimensional value space, two ordinary
conditions are simultaneously independent at one second-factor input.
The assumption is the actual pencil condition (every nonzero combination
is onto), not just the rank of the two maps separately. -/
theorem exists_two_conditions_independent1302 {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F G : V →ₗ[ℂ] (Fin 2→ℂ))
    (hF : Function.Surjective F)
    (hp : ∀ c : ℂ, Function.Surjective (G-c • F)) :
    ∃ y : V,F y 0*G y 1-F y 1*G y 0≠0 := by
  classical
  by_contra! hn
  obtain ⟨x,hx⟩:=hF (fun i=>if i=0 then 1 else 0)
  obtain ⟨y,hy⟩:=hF (fun i=>if i=1 then 1 else 0)
  have hx0 : F x 0=1 := by simpa using congrFun hx 0
  have hx1 : F x 1=0 := by simpa using congrFun hx 1
  have hy0 : F y 0=0 := by simpa using congrFun hy 0
  have hy1 : F y 1=1 := by simpa using congrFun hy 1
  have gx1 : G x 1=0 := by simpa [hx0,hx1] using hn x
  have gy0 : G y 0=0 := by simpa [hy0,hy1,neg_eq_zero] using hn y
  have hxy:=hn (x+y)
  simp only [map_add,Pi.add_apply,hx0,hx1,hy0,hy1,gx1,gy0,add_zero,zero_add,one_mul] at hxy
  have hxy' : G y 1=G x 0 := sub_eq_zero.mp hxy
  have hcomp (v : V) : G v 0=G x 0*F v 0 ∧ G v 1=G x 0*F v 1 := by
    have h1:=hn (x+v)
    have h2:=hn (y+v)
    have h0:=hn v
    simp only [map_add,Pi.add_apply,hx0,hx1,hy0,hy1,gx1,gy0,hxy',zero_add] at h1 h2
    constructor
    · linear_combination h0-h2
    · linear_combination h1-h0
  obtain ⟨v,hv⟩ := hp (G x 0) (fun i=>if i=0 then 1 else 0)
  have hv0:=congrFun hv 0
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    (hcomp v).1,sub_self] at hv0
  exact zero_ne_one hv0

#print axioms exists_two_conditions_independent1302
end RectangularH3.EvenDivisor
