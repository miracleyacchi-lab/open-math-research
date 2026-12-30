import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Basic

/- Exact combinatorial metadata for the independently reviewed SAME
   marked→marked group construction. Each assigned label is one genuine
   ordinary source/receiver mark; no numeric rank condition is here.
   Slots at base labels mean their true group sum, not an extra mark. -/
namespace RectangularH3.FBOriginalV24

abbrev SMFree (a:Nat):=Fin (a-6)×Fin 3

structure SameMarkedLayout (a n d:Nat) where
  six_le : 6≤a
  group : Fin n→Fin d
  base : Fin d→Fin n
  color : Fin d→Fin 4
  donor : Fin d→Fin 4
  third : Fin d→Fin 4
  freeLabel : SMFree a→Fin n
  freeOf : Fin n→SMFree a
  alpha : Fin d→Fin d→Bool
  slot : Fin d→Fin n→Option (Fin a)
  inH : Fin d→Fin a→Bool
  good : Fin d→Fin a→Bool
  targetLabel : Fin d→Fin a→Fin n
  ownLabel : Fin d→Fin a→Fin n
  donorLabel : Fin d→Fin a→Fin n
  badZeroLabel : Fin d→Fin a→Fin n
  badOneLabel : Fin d→Fin a→Fin n
  thirdLabel : Fin d→Fin a→Fin n
  base_group : ∀g,group (base g)=g
  color_ne_zero : ∀g,color g≠0
  donor_ne_zero : ∀g,donor g≠0
  third_ne_zero : ∀g,third g≠0
  colors_cover : ∀ g b,b=0∨b=color g∨b=donor g∨b=third g
  free_nonbase : ∀u,freeLabel u≠base (group (freeLabel u))
  free_color : ∀u,(color (group (freeLabel u))).val=u.2.val+1
  free_left : ∀u,freeOf (freeLabel u)=u
  free_right : ∀l,l≠base (group l)→freeLabel (freeOf l)=l
  base_slot_marked : ∀g h i,slot g (base h)=some i→i.val<6
  target_alpha : ∀g,alpha g g=false
  target_read : ∀g i,inH g i=true→
    group (targetLabel g i)=g ∧ slot g (targetLabel g i)=some i
  own_read : ∀g i,inH g i=false→good g i=true→
    color (group (ownLabel g i))=color g ∧
    alpha g (group (ownLabel g i))=true ∧ slot g (ownLabel g i)=some i
  donor_read : ∀g i,inH g i=false→good g i=true→
    color (group (donorLabel g i))=donor g ∧ slot g (donorLabel g i)=some i
  bad_zero_read : ∀g i,inH g i=false→good g i=false→
    color (group (badZeroLabel g i))=donor g ∧
    alpha g (group (badZeroLabel g i))=false ∧ slot g (badZeroLabel g i)=some i
  bad_one_read : ∀g i,inH g i=false→good g i=false→
    color (group (badOneLabel g i))=donor g ∧
    alpha g (group (badOneLabel g i))=true ∧ slot g (badOneLabel g i)=some i
  third_read : ∀g i,inH g i=false→
    color (group (thirdLabel g i))=third g ∧
    alpha g (group (thirdLabel g i))=false ∧ slot g (thirdLabel g i)=some i

#print axioms SameMarkedLayout
end RectangularH3.FBOriginalV24
