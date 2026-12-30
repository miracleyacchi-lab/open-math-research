import TriAAP3
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980
namespace RectangularH3.SmallW.Raw.Pivot
open Layout ApplyZ MediumAA
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 140000
variable {b c d E r h l k:ℕ}

/-- Check the two contact inequalities at the upper endpoint. -/
def testPG (l E d r u p g:ℕ):Bool:=
  let m:=l-(p-g)
  let D:=1+(r-u)*p-r*g
  decide (p-g≤l → D≤p*(d-g) → p*(E-p)<D+6*m*g)
def price6 (b d:ℕ):Bool:=
  let l:=b+3
  let E:=l+d
  let r:=5*b-E
  let u:=r*l/E
  (List.range (min E u+1)).all fun p=>
    (List.range (min p d)).all fun g=>testPG l E d r u p (g+1)

theorem pointwise (hc:h+c=r) (eq:E=b+3+d) (sum:r+E=5*b)
    (cost:c*E≤r*(b+3)) (ok:price6 b d=true)
    {p g:ℕ} (hg:0<g) (gp:g≤p) (gd:g≤d) (pc:p≤c) (pe:p≤E)
    (room:p-g≤b+3) (hi:1+h*p-r*g≤p*(d-g)):
    p*(E-p)<1+h*p-r*g+6*(b+3-(p-g))*g:=by
  let u:=r*(b+3)/E
  have cu:c≤u:=(Nat.le_div_iff_mul_le (by omega : 0<E)).mpr cost
  have low:1+(r-u)*p-r*g≤1+h*p-r*g:=by
    have aux:=Nat.mul_le_mul_right p (show r-u≤h by omega)
    omega
  unfold price6 at ok
  dsimp only at ok
  rw [←eq,show 5*b-E=r by omega] at ok
  have z:=List.all_eq_true.mp ok p (List.mem_range.mpr (by change p<min E u+1;omega))
  have y:=List.all_eq_true.mp z (g-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hg] at y
  unfold testPG at y
  dsimp only at y
  exact lt_of_lt_of_le ((of_decide_eq_true y) room (low.trans hi)) (Nat.add_le_add_right low _)

theorem exactGrid (hr:0<r) (hc:h+c=r) (eq:E=b+3+d) (sum:r+E=5*b)
    (cost:c*E≤r*(b+3)) (ok:price6 b d=true)
    (t:SmallVTestI 5 b r h 6 (b+3) E):GridSpan 5 b c r:=by
  classical
  have supply : SmallVSupply 5 b r h 6 (b+3) E:=ThirdV.supply714 (smallV720Special (smallVJet t))
  by_contra bad
  let I:={x:Fin (E+1)×Fin (E+1) // x.2.val≤x.1.val ∧ x.1.val-x.2.val≤b+3 ∧
    x.1.val*(E-x.1.val)<1+h*x.1.val-r*x.2.val+6*(b+3-(x.1.val-x.2.val))*x.2.val}
  have valid (i:I):Contact.Generic (fun u:SmallVVars 5 b r h→ℂ=>
      ∀F P,¬SmallVContact u F P i.val.1.val i.val.2.val):=
    smallVNoContact supply (by omega) i.property.1 i.property.2.1 i.property.2.2
  obtain ⟨u,F,P,p,g,exclude,con,hg,gp,gd,pc,pe,room,hi,_⟩:=
    smallVContact (by decide) (by omega) hr hc sum (by omega) eq bad (Contact.generic_forall valid)
  have less:=pointwise hc eq sum cost ok hg gp gd pc pe room hi
  let i:I:=⟨(⟨p,by omega⟩,⟨g,by omega⟩),gp,room,less⟩
  exact exclude i F P con

#print axioms pointwise
#print axioms exactGrid
end RectangularH3.SmallW.Raw.Pivot
