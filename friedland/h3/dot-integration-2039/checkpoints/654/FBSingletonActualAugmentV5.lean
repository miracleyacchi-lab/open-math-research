import FBSingletonFreeKernelV4
import FBCoordinateReceiverQuotientV3
import FBIntegerAugmentation

/- Exact actual distinct-block singleton sender augmentation. Source X
   rows live in the original A factor, the singleton source y is 1,
   receiver radial columns are literal complementary coordinate products,
   and every used correction is one genuine ordinary B velocity. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K G J Z A B E:Type*} [Field K]
variable [Fintype G] [Fintype J] [Fintype Z] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq G] [DecidableEq J] [DecidableEq Z] [DecidableEq A] [DecidableEq B]

/-- A true source X row is the group kernel basis on actual free A
    coordinates and the one selected marker coordinate on the last slots.
    Additional marked coordinates may be filled later for radial rank,
    which is a separate genuine common-open condition. -/
noncomputable def singletonSourceX (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) : GroupSourceRows G J Z→A→K :=
  fun l=>Function.extend tail (groupTailMatrix g0 l)
    (fun a=>if a=marker then groupXproj l (.inr ()) else 0)

/-- Literal selected receiver A rows: common true free columns and one
    marked A coordinate outside the free rows. -/
def singletonSelectedA (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) : (J⊕Unit)↪A where
  toFun := Sum.elim (fun j=>tail (.inl j)) (fun _=>marker)
  inj' := by
    rintro (j|u) (t|v) h
    · exact congrArg Sum.inl (Sum.inl.inj (tail.injective h))
    · exact (notTail (.inl j) h).elim
    · exact (notTail (.inl t) h.symm).elim
    · cases u;cases v;rfl

/-- Receiver coordinate selection is the actual product embedding; it
    never changes or duplicates a selected cell. -/
def singletonReceiverSelection (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) (sel:E↪(J⊕Unit)×B) : E↪(A×B) where
  toFun := fun e=>(singletonSelectedA g0 tail marker notTail (sel e).1,(sel e).2)
  inj' :=by
    intro e f h
    apply sel.injective
    exact Prod.ext ((singletonSelectedA g0 tail marker notTail).injective (congrArg Prod.fst h))
      (congrArg Prod.snd h)

/-- Real coordinate readback of the selected source X rows. -/
theorem singletonSourceX_selected (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) (l:GroupSourceRows G J Z) (j:J⊕Unit) :
    singletonSourceX (K:=K) g0 tail marker l (singletonSelectedA g0 tail marker notTail j)=groupXproj l j := by
  classical
  rcases j with j|u
  · change Function.extend tail (groupTailMatrix g0 l) _ (tail (.inl j))=_
    rw [tail.injective.extend_apply]
    rcases l with ⟨g,t|u⟩|u
    · exact if_congr (eq_comm) rfl rfl
    · rfl
    · rfl
  · cases u
    change Function.extend tail (groupTailMatrix g0 l) _ marker=_
    rw [Function.extend_apply' _ _ _ (fun ⟨f,h⟩=>notTail f h)]
    simp

/-- Literal ordinary B derivative x_l⊗f_b in row l of the source radial
    matrix. No other direction is needed in the singleton-group proof. -/
def singletonOrdinaryB (X:GroupSourceRows G J Z→A→K)
    (p:GroupSourceRows G J Z×B) : Matrix (GroupSourceRows G J Z) (A×B) K :=
  fun l t=>if l=p.1 then X p.1 t.1*(if t.2=p.2 then 1 else 0) else 0

/-- Exact projected value of a genuine ordinary B velocity, through the
    source summations and actual receiver coordinate quotient. -/
theorem singletonOrdinaryB_projected (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) (sel:E↪(J⊕Unit)×B)
    (p:GroupSourceRows G J Z×B) (g:G) (e:E) :
    ((groupJ0 (K:=K))*singletonOrdinaryB (singletonSourceX g0 tail marker) p *
      (receiverSelect (singletonReceiverSelection g0 tail marker notTail sel)).transpose) g e=
      groupJ0 g p.1*groupXproj p.1 (sel e).1*(if p.2=(sel e).2 then 1 else 0) := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (singletonReceiverSelection g0 tail marker notTail sel e)]
  · simp only [Matrix.transpose_apply,receiverSelect,if_pos rfl,mul_one]
    rw [Matrix.mul_apply,Finset.sum_eq_single p.1]
    · simp only [singletonOrdinaryB,if_pos rfl,singletonReceiverSelection,Function.Embedding.coeFn_mk]
      rw [singletonSourceX_selected]
      by_cases h:p.2=(sel e).2
      · simp [h]
      · simp [h,Ne.symm h]
    · intro i _ hi; simp [singletonOrdinaryB,hi]
    · simp
  · intro c _ hc
    simp [Matrix.transpose_apply,receiverSelect,Ne.symm hc]
  · simp

/-- Original ambient augmented formula is onto at a genuine distinct
    singleton-source group configuration. Receiver fixed mark can be any
    complementary cell and is kept as that exact coordinate radial. -/
theorem singleton_actual_distinct_augmentation (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) (sel:E↪(J⊕Unit)×B) :
    let rs:=singletonReceiverSelection g0 tail marker notTail sel
    letI : Fintype (Unselected rs) := Fintype.ofFinite _
    let X:=singletonSourceX (K:=K) g0 tail marker
    let A0 : Matrix (GroupSourceRows G J Z) (GroupTailRows G J Z g0) K:=fun l f=>X l (tail f)*1
    let Rb:Matrix (Unselected rs) (A×B) K:=(receiverRadial rs).transpose
    ∀ R:Matrix (GroupSourceRows G J Z) (A×B) K,
      ∃ V:Matrix (GroupTailRows G J Z g0) (A×B) K,
      ∃ Y:Matrix (GroupSourceRows G J Z) (Unselected rs) K,
      ∃ l:GroupSourceRows G J Z×B→K,A0*V+Y*Rb+(∑ p,l p•singletonOrdinaryB X p)=R := by
  classical
  dsimp only
  let rs:=singletonReceiverSelection g0 tail marker notTail sel
  let _ : Fintype (Unselected rs) := Fintype.ofFinite _
  let X:=singletonSourceX (K:=K) g0 tail marker
  let A0 : Matrix (GroupSourceRows G J Z) (GroupTailRows G J Z g0) K:=fun l f=>X l (tail f)*1
  let Rb:Matrix (Unselected rs) (A×B) K:=(receiverRadial rs).transpose
  have hA:A0=groupTailMatrix g0:= by
    ext l f
    change Function.extend tail (groupTailMatrix g0 l) _ (tail f)*1=_
    rw [tail.injective.extend_apply,mul_one]
  apply augmented_surjective A0 Rb groupJ0 (receiverSelect rs) (singletonOrdinaryB X)
  · rw [hA]
    exact groupTail_kernel g0
  · intro x hx
    rw [show Rb.transpose=receiverRadial rs by simp [Rb]]
    exact receiver_coordinate_kernel rs x hx
  · exact receiverSelect_onto rs
  · intro R
    obtain ⟨l,hl⟩:=singleton_group_projected_surjective sel R
    refine ⟨l,?_⟩
    ext g e
    simp only [Finset.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [singletonOrdinaryB_projected]
    simpa only [mul_assoc] using hl g e

#print axioms singletonSourceX_selected
#print axioms singletonOrdinaryB_projected
#print axioms singleton_actual_distinct_augmentation
end RectangularH3.FBOriginalV24
