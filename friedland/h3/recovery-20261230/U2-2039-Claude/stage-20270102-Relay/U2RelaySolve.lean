import U2RelayMap
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7900000
set_option maxRecDepth 28000
variable {a b c r : ℕ} (u : Relay.Plan a) (g i : Fin a) (j : Fin (u.h i)) (f : u.Link → ℂ)

theorem routeVal (e : i=g ∨ i=next59 g) :
    ∑ t, u.minusOut g i j t * u.solution g f t = u.fee f i j.val + u.freeVal g f (B i) j.val := by
  rw [minusOut,if_pos e,fee]
  by_cases lt : j.val<u.v i
  · rw [dif_pos lt,if_pos lt,u.onPlus,sumVal,value,dif_pos (lt_of_lt_of_le lt (u.via i))]
    rfl
  rw [dif_neg lt,if_neg lt,zero_add]
  simp [Interpolate.unit,Pi.single_apply,ite_mul,u.onF]

theorem freeG (n : ℕ) : u.freeVal g f g n=0 ∧ u.freeVal g f (next59 g) n=0 := by
  obtain ⟨_,a0,a1,b0,b1,_,w0,w1,_⟩ := u.distinct g
  simp [freeVal,Ne.symm a0,Ne.symm b0,Ne.symm w0,Ne.symm a1,Ne.symm b1,Ne.symm w1]

theorem solve (x : u.Link) :
    ∑ t, u.eqns g x t * u.solution g f t = f x := by
  rcases x with ⟨i,j,_|_⟩
  · change ∑ t, (positive (u.L i j) (u.R i j) t - Interpolate.unit (u.F (next59 i) j) t)*u.solution g f t = _
    simp only [sub_mul,Finset.sum_sub_distrib,u.onPlus,sumVal]
    simp [Interpolate.unit,Pi.single_apply,ite_mul,u.onF]
  change ∑ t, (negative (u.L i j) (u.R i j) t - u.minusOut g i j t)*u.solution g f t = _
  simp only [sub_mul,Finset.sum_sub_distrib,u.onMinus]
  have dg := u.distinct g
  obtain ⟨ng,_,_,_,_,ba,_,_,wa,wb⟩ := dg
  by_cases e : i=g ∨ i=next59 g
  · rw [u.routeVal g i j f e]
    rcases e with rfl|rfl
    · simp only [difVal,if_true,Fin.eta,freeVal,if_neg ba,value,dif_pos j.isLt]
      ring
    simp only [difVal,if_neg ng,if_true,Fin.eta,freeVal,if_neg wa,if_neg wb,value,dif_pos j.isLt]
    ring
  obtain ⟨n1,n2⟩ := not_or.mp e
  simp [difVal,n1,n2,minusOut]

theorem vanishNext (p : u.Row (next59 g)) : u.solution g f ⟨next59 g,p⟩=0 := by
  have ng := (u.distinct g).1
  rcases p with ⟨j,_|_⟩|j
  · change (u.sumVal g (next59 g) j f-u.difVal g (next59 g) j f)/2=0
    rw [sumVal,show next59 (next59 g)=A g from rfl]
    simp [freeVal,value,difVal,ng]
  · change (u.sumVal g (next59 g) j f+u.difVal g (next59 g) j f)/2=0
    rw [sumVal,show next59 (next59 g)=A g from rfl]
    simp [freeVal,value,difVal,ng]
  exact (u.freeG g f j.val).2

theorem vanish (x : u.Point) (e : u.blk x=g ∨ u.blk x=next59 g)
    (ne : x∉univ.image (u.L g)) : u.solution g f x = 0 := by
  rcases x with ⟨i,p⟩
  change i=g ∨ i=next59 g at e
  rcases e with e|e <;> subst i
  · rcases p with ⟨j,_|_⟩|j
    · exact (ne (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
    · change (u.sumVal g g j f+u.difVal g g j f)/2=0
      rw [sumVal,(u.freeG g f j.val).2,difVal,if_pos rfl,add_zero,add_neg_cancel,zero_div]
    exact (u.freeG g f j.val).1
  exact u.vanishNext g f p

def inverse : Matrix u.Point u.Link ℂ := Matrix.of fun i h => u.solution g (Pi.single h 1) i

theorem right : u.eqns g*u.inverse g=1 := by
  ext h k
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact (u.solve g (Pi.single k 1) h).trans (by simp [Pi.single_apply])

#print axioms solve
#print axioms vanish
#print axioms right
end
end RectangularH3.U2Jan.Relay.Plan
