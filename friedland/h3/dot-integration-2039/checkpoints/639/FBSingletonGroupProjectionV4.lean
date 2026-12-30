import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/- Actual singleton sender: group labels J⊕Unit have T actual source
   projected A coordinates, with Unit the one genuine marked A row.
   Receiver selects actual coordinate cells; ordinary B velocities alone
   supply any desired projected residual matrix. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K G J Z B E:Type*} [CommRing K]
variable [Fintype G] [Fintype J] [Fintype Z] [Fintype B]
variable [DecidableEq G] [DecidableEq J] [DecidableEq B]

abbrev GroupSourceRows (G J Z:Type*) := (G×(J⊕Unit))⊕Z

def groupJ0 : Matrix G (GroupSourceRows G J Z) K :=fun g l=>match l with
  | .inl j=>if g=j.1 then 1 else 0
  | .inr _=>0

def groupXproj : Matrix (GroupSourceRows G J Z) (J⊕Unit) K :=fun l x=>match l with
  | .inl (_, .inl j)=>match x with
      | .inl t=>if t=j then 1 else 0
      | .inr _=>0
  | .inl (_, .inr _)=>match x with
      | .inl _=>-1
      | .inr _=>1
  | .inr _=>0

omit [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- The left conormal J0 really sums each physical group, with no leftover
    contribution. This is used for the explicit free-source kernel. -/
theorem groupJ0_mulVec (z:GroupSourceRows G J Z→K) (g:G) :
    (groupJ0 (K:=K)).mulVec z g = (∑ j:J,z (.inl (g,.inl j)))+z (.inl (g,.inr ())) := by
  classical
  change (∑ l:GroupSourceRows G J Z,groupJ0 g l*z l)=_
  rw [Fintype.sum_sum_type]
  simp only [groupJ0,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single g]
  · rw [Fintype.sum_sum_type]
    simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- Actual receiver coordinate selection and literal B-axis derivatives.
    The deformed ordinary X factors are not copied between receivers: this
    is a single distinct-block witness, with the source J0 and Xproj fixed.
    Same-block singleton is handled by ordinary A velocities separately. -/
theorem singleton_group_projected_surjective
    (sel:E↪(J⊕Unit)×B) (R:Matrix G E K) :
    ∃ l:GroupSourceRows G J Z×B→K,∀ g e,
      (∑ p:GroupSourceRows G J Z×B,l p * groupJ0 g p.1 *
        groupXproj p.1 (sel e).1 * (if p.2=(sel e).2 then 1 else 0))=R g e := by
  classical
  let T (g:G) (x:J⊕Unit) (b:B) : K := Function.extend sel (R g) (fun _=>0) (x,b)
  have ht (g:G) (e:E) : T g (sel e).1 (sel e).2=R g e := by
    exact sel.injective.extend_apply _ _ _
  let l:GroupSourceRows G J Z×B→K:=fun p=>match p.1 with
    | .inl (g,.inl j)=>T g (.inl j) p.2+T g (.inr ()) p.2
    | .inl (g,.inr _)=>T g (.inr ()) p.2
    | .inr _=>0
  refine ⟨l,?_⟩
  intro g e
  let b0: B := (sel e).2
  let x0: J⊕Unit := (sel e).1
  rw [Fintype.sum_prod_type]
  have collapse (p:GroupSourceRows G J Z) :
      (∑ b:B,l (p,b)*groupJ0 g p*groupXproj p x0*(if b=b0 then 1 else 0))=
        l (p,b0)*groupJ0 g p*groupXproj p x0 := by
    rw [Finset.sum_eq_single b0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  change (∑ p:GroupSourceRows G J Z,∑ b:B,l (p,b)*groupJ0 g p*groupXproj p x0*(if b=b0 then 1 else 0))=R g e
  simp_rw [collapse]
  rw [Fintype.sum_sum_type]
  simp only [groupJ0,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single g]
  · rw [Fintype.sum_sum_type]
    have hlocal (x:J⊕Unit) :
        (∑ t:J, l ((.inl (g,.inl t):GroupSourceRows G J Z),b0) *
          groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) x) +
        (∑ u:Unit, l ((.inl (g,.inr u):GroupSourceRows G J Z),b0) *
          groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) x) = T g x b0 := by
      cases x with
      | inl j =>
        have hn : (∑ t:J,l ((.inl (g,.inl t):GroupSourceRows G J Z),b0) *
            groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) (.inl j)) =
            T g (.inl j) b0 + T g (.inr ()) b0 := by
          rw [Finset.sum_eq_single j]
          · simp [l,groupXproj]
          · intro t _ hn; simp [groupXproj,Ne.symm hn]
          · simp
        have hl : (∑ u:Unit,l ((.inl (g,.inr u):GroupSourceRows G J Z),b0)*
            groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) (.inl j)) = -(T g (.inr ()) b0) := by
          simp [l,groupXproj]
        calc
          _ = (T g (.inl j) b0 + T g (.inr ()) b0) + -(T g (.inr ()) b0) :=
            congrArg₂ (·+·) hn hl
          _ = _ := by simp
      | inr u =>
        cases u
        have hn : (∑ t:J,l ((.inl (g,.inl t):GroupSourceRows G J Z),b0)*
            groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) (.inr ()))=0 := by
          apply Finset.sum_eq_zero
          intro t _
          simp [groupXproj]
        have hl : (∑ u:Unit,l ((.inl (g,.inr u):GroupSourceRows G J Z),b0)*
            groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) (.inr ()))=T g (.inr ()) b0 := by
          simp [l,groupXproj]
        calc
          _ = 0 + T g (.inr ()) b0 := congrArg₂ (·+·) hn hl
          _ = _ := zero_add _
    change (∑ t:J,l ((.inl (g,.inl t):GroupSourceRows G J Z),b0)*
      (if g=g then (1:K) else 0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) x0)+
      (∑ u:Unit,l ((.inl (g,.inr u):GroupSourceRows G J Z),b0)*
      (if g=g then (1:K) else 0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) x0)=R g e
    have hg : (if g=g then (1:K) else 0)=1 := if_pos rfl
    have strip (c x:K) : c*(if g=g then (1:K) else 0)*x=c*x := by
      calc
        _ = c*1*x := congrArg (fun z:K=>c*z*x) hg
        _ = c*x := congrArg (fun z:K=>z*x) (mul_one c)
    have hn : (∑ t:J,l ((.inl (g,.inl t):GroupSourceRows G J Z),b0)*(if g=g then (1:K) else 0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) x0) = ∑ t:J,l ((.inl (g,.inl t):GroupSourceRows G J Z),b0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inl t)) x0 := by
      apply Finset.sum_congr rfl
      intro t _
      exact strip _ _
    have hl : (∑ u:Unit,l ((.inl (g,.inr u):GroupSourceRows G J Z),b0)*(if g=g then (1:K) else 0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) x0) = ∑ u:Unit,l ((.inl (g,.inr u):GroupSourceRows G J Z),b0)*groupXproj (K:=K) (G:=G) (J:=J) (Z:=Z) (.inl (g,.inr u)) x0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact strip _ _
    exact (congrArg₂ (·+·) hn hl).trans ((hlocal x0).trans (ht g e))
  · intro g' _ hg
    simp [Ne.symm hg]
  · simp

#print axioms groupJ0_mulVec
#print axioms singleton_group_projected_surjective
end RectangularH3.FBOriginalV24
