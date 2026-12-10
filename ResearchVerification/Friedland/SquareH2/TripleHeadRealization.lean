import ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
import ResearchVerification.Friedland.SquareH2.OddCountSchedule
import ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

/-! Transport the actual overmarked triple detector into the common
grouped polynomial space. The only extra geometric input of this
module is the *stated* normalized overmark rank theorem. All factor
labels and sender differences are those of the original construction. -/

namespace ResearchVerification.Friedland.SquareH2.TripleHeadRealization

open Matrix MvPolynomial GroupedCollisionGlue GroupedPolynomialAssembly
open TripleKernelGroupAssembly
open scoped BigOperators Classical

variable {I R G O : Type} {m d E : ℕ}

abbrev Labels (m d E : ℕ) (g : O → ℕ) :=
  PairLocalRealization.Labels (Marks m d) (Fin E) (fun o => Fin (g o))

def own (g : O → ℕ) (e : Labels m d E g ≃ R) (p : Marks m d) : R :=
  e (.inl p)
def external (g : O → ℕ) (e : Labels m d E g ≃ R) (p : Fin E) : R :=
  e (.inr (.inl p))
def outgoingLabel (g : O → ℕ) (e : Labels m d E g ≃ R)
    (o : O) (i : Fin (g o)) : R := e (.inr (.inr ⟨o,i⟩))

noncomputable def recv (g : O → ℕ) (e : Labels m d E g ≃ R)
    (group : R → G) (X : Marks m d → Fin 3 → ℂ) (j : G) : Fin 3 → ℂ :=
  if h : ∃ p,group (own g e p)=j then X (Classical.choose h) else 0

theorem recv_eq (g : O → ℕ) (e : Labels m d E g ≃ R)
    (group : R → G) (X : Marks m d → Fin 3 → ℂ)
    (hinj : Function.Injective (group ∘ own g e)) (p : Marks m d) :
    recv g e group X (group (own g e p))=X p := by
  classical
  have h : ∃ q,group (own g e q)=group (own g e p) := ⟨p,rfl⟩
  unfold recv
  rw [dif_pos h]
  exact congrArg X (hinj (Classical.choose_spec h))

/-- For the identity basis in the triple grouped detector, the
matrix pairing equals a literal trilinear evaluation. -/
theorem dot_eq (F : TripleOwnConormal.Tensor (Fin m)) (l : Fin 3)
    (y z : Fin m → ℂ) :
    dotProduct (((TripleGroupedDetector.transform
      (fun a i j => F (a,i,j)) dirs) l).mulVec y) z =
      eval3 F (EvenBorderWitness.unit l) y z := by
  classical
  have H : TripleGroupedDetector.transform (fun a i j => F (a,i,j)) dirs l =
      (fun j i => F (l,i,j)) := by
    ext j i
    simp [TripleGroupedDetector.transform,dirs,ite_mul]
  rw [H,EvenBorderWitness.eval_first]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_comm

theorem diff_eval (F : TripleOwnConormal.Tensor (Fin m))
    (x : Fin 3 → ℂ) (y z : Fin m → ℂ) (a b : ℂ) :
    eval3 F (fun i => a*x i-b*x i) y z=(a-b)*eval3 F x y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 2500000 in
/-- The head has singleton own groups. Hence arbitrary receiver
vectors for its overmarks can be assigned to the actual shared
group variables, with no constraint from a preceding block. -/
theorem realize [Fintype I] [Fintype R] [Fintype O]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (first : Fin 3 ≃ {i : I // block i=0})
    (g : O → ℕ) (label : Labels m d E g ≃ R)
    (hown : ∀ p,owner (own g label p)=0)
    (hout : ∀ o (j : Fin (g o)),owner (outgoingLabel g label o j)=1)
    (hgroup : ∀ o (i j : Fin (g o)),
      group (outgoingLabel g label o i)=group (outgoingLabel g label o j))
    (hscale : Function.Injective scale)
    (hownGroup : Function.Injective (group ∘ own g label))
    (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (y z : ∀ o,Fin (g o) → Fin m → ℂ)
    (hdet : ∀ F : TripleOwnConormal.Tensor (Fin m),
      Conormal (ownX s t u) (ownY u) (ownZ u) F →
      TripleMinrankOpen.Radial (ext u) F →
      (∀ o,TripleGroupZPivot.Incident
        (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
        (y o) (z o)) → F=0) :
    ∃ v : P I (Fin m) (Fin m) R G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block owner group scale 0).map (eval v)).mulVec := by
  classical
  let Y (q : R) : Fin m → ℂ :=
    match label.symm q with
    | .inl p => ownY u p
    | .inr (.inl p) => fun j => ext u (p,.inl j)
    | .inr (.inr p) => y p.1 p.2
  let Z (q : R) : Fin m → ℂ :=
    match label.symm q with
    | .inl p => ownZ u p
    | .inr (.inl p) => fun j => ext u (p,.inr j)
    | .inr (.inr p) => z p.1 p.2
  let w : P I (Fin m) (Fin m) R G → ℂ := fun q => match q with
    | .inl (.inl (j,i)) => if hi : block i=0 then
        recv g label group (ownX s t u) j (first.symm ⟨i,hi⟩) else 0
    | .inl (.inr (_,i)) => if hi : block i=0 then
        EvenBorderWitness.unit (0 : Fin 3) (first.symm ⟨i,hi⟩) else 0
    | .inr (p,.inl j) => Y p j
    | .inr (p,.inr j) => Z p j
  let X (q : R) (l : Fin 3) := eval w (xp block owner group scale q (first l).val)
  have hY (q : R) : (fun j => eval w (yp q j))=Y q := by
    funext j
    simp [yp,w]
  have hZ (q : R) : (fun j => eval w (zp q j))=Z q := by
    funext j
    simp [zp,w]
  have hXown (p : Marks m d) : X (own g label p)=ownX s t u p := by
    funext l
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hown p,hb,w,H,recv_eq g label group (ownX s t u) hownGroup p]
  have hXout (o : O) (j : Fin (g o)) (l : Fin 3) :
      X (outgoingLabel g label o j) l=
        scale (outgoingLabel g label o j)*EvenBorderWitness.unit 0 l := by
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hout o j,hb,w,H]
  have hyOwn (p : Marks m d) : Y (own g label p)=ownY u p := by
    simp [Y,own]
  have hzOwn (p : Marks m d) : Z (own g label p)=ownZ u p := by
    simp [Z,own]
  have hyExt (p : Fin E) : Y (external g label p)=fun j => ext u (p,.inl j) := by
    simp [Y,external]
  have hzExt (p : Fin E) : Z (external g label p)=fun j => ext u (p,.inr j) := by
    simp [Z,external]
  have hyOut (o : O) (j : Fin (g o)) : Y (outgoingLabel g label o j)=y o j := by
    simp [Y,outgoingLabel]
  have hzOut (o : O) (j : Fin (g o)) : Z (outgoingLabel g label o j)=z o j := by
    simp [Z,outgoingLabel]
  refine ⟨w,ActualLocalMatrixBridge.surj block owner group scale 0 first
    (Equiv.refl (Fin m)) w ?_⟩
  change ActualLocalMatrixBridge.Test owner group 0 X
    (fun p j => eval w (yp p j)) (fun p j => eval w (zp p j))
  rw [funext hY,funext hZ]
  intro F hrad hlocal hcross
  have ho : Conormal (ownX s t u) (ownY u) (ownZ u) F := by
    refine ⟨?_,?_,?_⟩
    · intro p a
      simpa only [hyOwn,hzOwn] using hrad (own g label p) a
    · intro p a
      simpa only [hXown,hzOwn] using (hlocal (own g label p) (hown p)).1 a
    · intro p a
      simpa only [hXown,hyOwn] using (hlocal (own g label p) (hown p)).2 a
  have hr : TripleMinrankOpen.Radial (ext u) F := by
    intro p l
    have H := hrad (external g label p) (EvenBorderWitness.unit l)
    rw [hyExt,hzExt,EvenBorderWitness.eval_first] at H
    exact H
  apply hdet F ho hr
  intro o
  constructor
  · intro j i
    change dotProduct (((TripleGroupedDetector.transform
      (fun l i j => F (l,i,j)) dirs) 0).mulVec (y o j)) (z o i)=0
    rw [dot_eq]
    by_cases he : i=j
    · subst j
      simpa only [hyOut,hzOut] using hrad (outgoingLabel g label o i)
        (EvenBorderWitness.unit (0:Fin 3))
    · have hn : outgoingLabel g label o i≠outgoingLabel g label o j := by
        intro h
        have H := label.injective h
        have H' : (⟨o,i⟩ : Σ o,Fin (g o))=⟨o,j⟩ :=
          Sum.inr.inj (Sum.inr.inj H)
        exact he (Sigma.mk.inj_iff.mp H').2.eq
      have H := hcross (outgoingLabel g label o i) (outgoingLabel g label o j)
        (hout o i) (hout o j) (hgroup o i j)
      simp only [hXout,hyOut,hzOut,diff_eval] at H
      exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (fun h => hn (hscale h)))
  · intro i l
    change dotProduct (((TripleGroupedDetector.transform
      (fun l i j => F (l,i,j)) dirs) l).mulVec (y o i)) (z o i)=0
    rw [dot_eq]
    simpa only [hyOut,hzOut] using hrad (outgoingLabel g label o i)
      (EvenBorderWitness.unit l)

end ResearchVerification.Friedland.SquareH2.TripleHeadRealization
