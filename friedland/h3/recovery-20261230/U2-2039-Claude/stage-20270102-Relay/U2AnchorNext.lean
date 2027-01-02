import U2AnchorCells
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate Compact Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
variable {a b c k : ℕ} (u : Relay.Plan a) (g : Fin a)

def plus (j : Fin (u.h g)) : u.Link := ⟨g,j,false⟩
def hold (j : Fin (u.h g)) : u.Row (next59 g) := .inr (Fin.castLE (u.room g (next59 g)) j)

theorem pivot (j : Fin (u.h g)) (h : u.Link) :
    u.eqns g h (u.F (next59 g) j) = if h=u.plus g j then -1 else 0 := by
  let x := u.F (next59 g) j
  have lp (i : Fin a) (l : Fin (u.h i)) : x≠u.L i l := by
    intro e
    have a0 : next59 g=i := congrArg u.blk e
    subst i
    simp [x,F,L] at e
  have rp (i : Fin a) (l : Fin (u.h i)) : x≠u.R i l := by
    intro e
    have a0 : next59 g=i := congrArg u.blk e
    subst i
    simp [x,F,R] at e
  have zp (i : Fin a) (l : Fin (u.h i)) : positive (u.L i l) (u.R i l) x=0 := by
    simp [positive,Interpolate.unit,lp,rp]
  rcases h with ⟨i,l,_|_⟩
  · change positive (u.L i l) (u.R i l) x - Interpolate.unit (u.F (next59 i) l) x=_
    rw [zp]
    by_cases e : i=g
    · subst i
      simp [x,F,plus,Interpolate.unit,Pi.single_apply,eq_comm]
      split <;> simp
    have ne : x≠u.F (next59 i) l := by
      intro he
      have r : next59 g=next59 i := congrArg u.blk he
      exact e (by rw [←u.back i,←r,u.back])
    simp [plus,e,Interpolate.unit,ne]
  change negative (u.L i l) (u.R i l) x - u.minusOut g i l x=_
  have no : u.minusOut g i l x=0 := by
    unfold minusOut
    split
    next e =>
      split
      · exact zp _ _
      have n : next59 g ≠ B i := by
        rcases e with rfl|rfl
        · exact (u.distinct i).2.2.2.2.1.symm
        exact (u.distinct g).2.2.2.2.2.2.2.1.symm
      have t : x≠u.F (B i) l := fun eq => n (congrArg u.blk eq)
      simp [Interpolate.unit,t]
    rfl
  rw [no]
  have nd : (⟨i,l,true⟩ : u.Link)≠u.plus g j := by
    intro he
    have h0 : true=false := congrArg (fun t : u.Link => t.2.2) he
    contradiction
  rw [if_neg nd]
  simp [negative,Interpolate.unit,lp,rp]

def changeCol : Matrix u.Point u.Link ℂ := Matrix.of fun x h =>
  if e : ∃ j,h=u.plus g j then -(Interpolate.unit (u.F (next59 g) e.choose) x)
  else u.inverse g x h

theorem altRight : u.eqns g*u.changeCol g=1 := by
  ext h k
  by_cases e : ∃ j,k=u.plus g j
  · simp only [Matrix.mul_apply,changeCol,Matrix.of_apply,dif_pos e]
    simp only [Interpolate.unit,Pi.single_apply,mul_neg,mul_ite,mul_one,mul_zero,
      Finset.sum_neg_distrib,Finset.sum_ite_eq',mem_univ,if_true]
    rw [u.pivot g e.choose h,←e.choose_spec,Matrix.one_apply]
    split <;> simp
  have t := congrArg (fun M : Matrix u.Link u.Link ℂ => M h k) (u.right g)
  simpa only [Matrix.mul_apply,changeCol,Matrix.of_apply,dif_neg e] using t

theorem dropFirst (x : u.Point) (e : u.blk x=g) (h : u.Link) :
    u.changeCol g x h=0 := by
  by_cases t : ∃ j,h=u.plus g j
  · have ne : x≠u.F (next59 g) t.choose := fun he =>
      (u.distinct g).1 ((congrArg u.blk he).symm.trans e)
    simp [changeCol,t,Interpolate.unit,ne]
  simp only [changeCol,Matrix.of_apply,dif_neg t]
  by_cases hx : x∈univ.image (u.L g)
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have nh : u.plus g j≠h := fun eq => t ⟨j,eq.symm⟩
    let f : u.Link → ℂ := Pi.single h 1
    have z : f ⟨g,j,false⟩=0 := Pi.single_eq_of_ne nh _
    change (u.sumVal g g j f-u.difVal g g j f)/2=0
    rw [sumVal,difVal,if_pos rfl,z,(u.freeG g f j.val).2]
    simp
  exact u.vanish g (Pi.single h 1) x (.inl e) hx

theorem after (size : k+u.h g≤u.M (next59 g)) : u.Free g (next59 g) k := by
  let T := univ.image (u.hold g)
  let S := univ \ T
  have cap : k≤S.card := by
    have bound : T.card≤u.h g := card_image_le.trans (by simp)
    have num := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ,u.row] at num
    unfold S
    omega
  let f : Fin k → u.Point := fun j => ⟨next59 g,(S.equivFin.symm (Fin.castLE cap j)).val⟩
  have inj : Function.Injective f := by
    intro j l eq
    have e : (S.equivFin.symm (Fin.castLE cap j)).val = (S.equivFin.symm (Fin.castLE cap l)).val := by
      simpa [f] using eq
    exact Fin.castLE_injective cap (S.equivFin.symm.injective (Subtype.ext e))
  refine ⟨_,_,⟨f,inj⟩,u.untouched g,u.altRight g,u.dropFirst g,fun _ => rfl,?_⟩
  intro j h
  by_cases e : ∃ l,h=u.plus g l
  · have ne : f j≠u.F (next59 g) e.choose := by
      intro he
      apply (mem_sdiff.mp (S.equivFin.symm (Fin.castLE cap j)).property).2
      exact mem_image.mpr ⟨e.choose,mem_univ _,by simpa [f,F,hold] using he.symm⟩
    change u.changeCol g (f j) h=0
    simp [changeCol,e,Interpolate.unit,ne]
  simp only [changeCol,Matrix.of_apply,dif_neg e]
  exact u.vanishNext g (Pi.single h 1) _

#print axioms pivot
#print axioms altRight
#print axioms after
end
end RectangularH3.U2Jan.Relay.Plan
