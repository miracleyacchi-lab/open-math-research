import FBSingletonFreeKernelV5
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
    exact Prod.ext ((singletonSelectedA g0 tail marker notTail).injective (congrArg (fun t:A×B=>t.1) h))
      (congrArg (fun t:A×B=>t.2) h)

omit [Fintype G] [Fintype J] [Fintype Z] [Fintype A] in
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

omit [Fintype E] in
/-- Exact projected value of a genuine ordinary B velocity, through the
    source summations and actual receiver coordinate quotient. -/
theorem singletonOrdinaryB_projected (g0:G) (tail:GroupTailRows G J Z g0↪A)
    (marker:A) (notTail:∀ f,tail f≠marker) (sel:E↪(J⊕Unit)×B)
    (p:GroupSourceRows G J Z×B) (g:G) (e:E) :
    (((groupJ0 (K:=K) : Matrix G (GroupSourceRows G J Z) K)*singletonOrdinaryB (singletonSourceX (K:=K) g0 tail marker) p : Matrix G (A×B) K)*
      (receiverSelect (K:=K) (singletonReceiverSelection g0 tail marker notTail sel)).transpose : Matrix G E K) g e=
      groupJ0 (K:=K) g p.1*groupXproj (K:=K) p.1 (sel e).1*(if p.2=(sel e).2 then (1:K) else 0) := by
  classical
  let X:GroupSourceRows G J Z→A→K:=singletonSourceX (K:=K) g0 tail marker
  let rs:=singletonReceiverSelection g0 tail marker notTail sel
  let J0:Matrix G (GroupSourceRows G J Z) K:=groupJ0 (K:=K)
  let C:Matrix (GroupSourceRows G J Z) (A×B) K:=singletonOrdinaryB X p
  let F:Matrix E (A×B) K:=receiverSelect (K:=K) rs
  let JC : Matrix G (A×B) K:=J0*C
  let JCF : Matrix G E K:=JC*F.transpose
  have hproj : JCF g e=JC g (rs e) := by
    calc
      _ = F.mulVec (fun t=>JC g t) e := by
        change (∑ t:A×B,JC g t*F e t)=∑ t:A×B,F e t*JC g t
        apply Finset.sum_congr rfl
        intro t _
        exact mul_comm _ _
      _ = _ := receiverSelect_mulVec (K:=K) rs (fun t=>JC g t) e
  have hrow : JC g (rs e)=J0 g p.1*(X p.1 (rs e).1*(if (rs e).2=p.2 then (1:K) else 0)) := by
    change (∑ l:GroupSourceRows G J Z,J0 g l*C l (rs e))=_
    rw [Finset.sum_eq_single p.1]
    · have hc : C p.1 (rs e)=X p.1 (rs e).1*(if (rs e).2=p.2 then (1:K) else 0) := by
        change (if p.1=p.1 then X p.1 (rs e).1*(if (rs e).2=p.2 then (1:K) else 0) else 0)=_
        exact if_pos rfl
      exact congrArg (fun z:K=>J0 g p.1*z) hc
    · intro l _ hl
      have hc:C l (rs e)=0 := by
        change (if l=p.1 then X p.1 (rs e).1*(if (rs e).2=p.2 then (1:K) else 0) else 0)=0
        exact if_neg hl
      exact (congrArg (fun z:K=>J0 g l*z) hc).trans (mul_zero _)
    · simp
  have hx : X p.1 (rs e).1=groupXproj (K:=K) p.1 (sel e).1 := singletonSourceX_selected (K:=K) g0 tail marker notTail p.1 (sel e).1
  have hb : (if (rs e).2=p.2 then (1:K) else 0)=(if p.2=(sel e).2 then 1 else 0) := by
    change (if (sel e).2=p.2 then (1:K) else 0)=(if p.2=(sel e).2 then 1 else 0)
    by_cases he:p.2=(sel e).2
    · have h1:(if (sel e).2=p.2 then (1:K) else 0)=1:=if_pos he.symm
      have h2:(if p.2=(sel e).2 then (1:K) else 0)=1:=if_pos he
      exact h1.trans h2.symm
    · have h1:(if (sel e).2=p.2 then (1:K) else 0)=0:=if_neg (Ne.symm he)
      have h2:(if p.2=(sel e).2 then (1:K) else 0)=0:=if_neg he
      exact h1.trans h2.symm
  change JCF g e = J0 g p.1*groupXproj (K:=K) p.1 (sel e).1*(if p.2=(sel e).2 then 1 else 0)
  calc
    _ = JC g (rs e) := hproj
    _ = J0 g p.1*(X p.1 (rs e).1*(if (rs e).2=p.2 then 1 else 0)) := hrow
    _ = J0 g p.1*(groupXproj (K:=K) p.1 (sel e).1*(if p.2=(sel e).2 then 1 else 0)) := congrArg (fun z:K=>J0 g p.1*z) (congrArg₂ (·*·) hx hb)
    _ = _ := (mul_assoc _ _ _).symm

omit [Fintype E] in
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
    obtain ⟨l,hl⟩:=singleton_group_projected_surjective (K:=K) (G:=G) (J:=J) (Z:=Z) (B:=B) (E:=E) sel R
    refine ⟨l,?_⟩
    ext g e
    simp only [Matrix.sum_apply,Matrix.smul_apply]
    change (∑ p:GroupSourceRows G J Z×B,l p * ((((groupJ0 (K:=K) : Matrix G (GroupSourceRows G J Z) K)*singletonOrdinaryB X p : Matrix G (A×B) K)*(receiverSelect (K:=K) rs).transpose : Matrix G E K) g e))=R g e
    calc
      _ = ∑ p:GroupSourceRows G J Z×B,l p * (groupJ0 (K:=K) g p.1 * groupXproj (K:=K) p.1 (sel e).1 * (if p.2=(sel e).2 then (1:K) else 0)) := by
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg (fun z:K=>l p*z) (singletonOrdinaryB_projected (K:=K) g0 tail marker notTail sel p g e)
      _ = _ := by simpa only [mul_assoc] using hl g e

#print axioms singletonSourceX_selected
#print axioms singletonOrdinaryB_projected
#print axioms singleton_actual_distinct_augmentation
end RectangularH3.FBOriginalV24
