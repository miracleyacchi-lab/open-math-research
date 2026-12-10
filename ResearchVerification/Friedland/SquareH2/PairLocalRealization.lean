import ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge
import ResearchVerification.Friedland.SquareH2.PairLocalMinrank
import ResearchVerification.Friedland.SquareH2.GroupChartCover
import ResearchVerification.Friedland.PairOwnActual

/-! The actual local pair witness in the common global parameter
space. Own labels, external labels and outgoing labels partition
the original point set. All factors are assigned to original
labels, and no extra radial pair is introduced. The sender
direction can be fixed to the first coordinate unit in every
outgoing group, and the other basis direction to the second. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalRealization

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open GroupedCollisionGlue GroupedPolynomialAssembly PairOwnActual
open scoped BigOperators Classical

variable {I J R G K U E O : Type} {L : O → Type}

abbrev Labels (K E : Type) (L : O → Type) := K ⊕ (E ⊕ (Σ o,L o))

def own (e : Labels K E L ≃ R) (i : K) : R := e (.inl i)
def external (e : Labels K E L ≃ R) (i : E) : R := e (.inr (.inl i))
def outgoing (e : Labels K E L ≃ R) (o : O) (i : L o) : R :=
  e (.inr (.inr ⟨o,i⟩))

noncomputable def dir (s : Fin 2) : Fin 2 → ℂ :=
  EvenBorderWitness.unit s

theorem dir_zero_nonzero : dir 0 ≠ 0 := by
  intro h
  have H := congrFun h (0 : Fin 2)
  simp [dir,EvenBorderWitness.unit] at H

theorem dir_pencil (c : ℂ) : (fun l => dir 1 l-c*dir 0 l) ≠ 0 := by
  intro h
  have H := congrFun h (1 : Fin 2)
  norm_num [dir,EvenBorderWitness.unit] at H

noncomputable def recvSlope (label : Labels K E L ≃ R) (group : R → G)
    (t : K → ℂ) (g : G) : ℂ := by
  classical
  exact if h : ∃ i,group (own label i)=g then t (Classical.choose h) else 0

theorem recv_own (label : Labels K E L ≃ R) (group : R → G) (t : K → ℂ)
    (ht : ∀ i j,group (own label i)=group (own label j) → t i=t j) (i : K) :
    recvSlope label group t (group (own label i))=t i := by
  classical
  have H : ∃ j,group (own label j)=group (own label i) := ⟨i,rfl⟩
  simp only [recvSlope,dif_pos H]
  exact ht _ _ (Classical.choose_spec H)

theorem dot_eq_eval [Fintype K] [Fintype U] (F : Tensor K U)
    (s : Fin 2) (y z : Axis K U → ℂ) :
    dotProduct ((MultiRadialSelection.combination (fun l i j => F (l,i,j))
      (dir s)).mulVec y) z=eval3 F (dir s) y z := by
  classical
  have H : MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir s)=
      (fun j i => F (s,i,j)) := by
    ext j i
    simp [MultiRadialSelection.combination,dir,EvenBorderWitness.unit,ite_mul]
  rw [H]
  change (∑ j : Axis K U,(∑ i : Axis K U,F (s,i,j)*y i)*z j)=_
  rw [show dir s=EvenBorderWitness.unit s from rfl,EvenBorderWitness.eval_first]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem eval_difference [Fintype K] [Fintype U]
    (F : Tensor K U) (d : Fin 2 → ℂ) (y z : Axis K U → ℂ) (a b : ℂ) :
    eval3 F (fun l => a*d l-b*d l) y z=(a-b)*eval3 F d y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 2000000 in
/-- Turn the normalized pair detector into an ACTUAL global local
matrix witness. The group equality and distinct sender scales
are exactly those of the original collision construction. -/
theorem realize [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [Fintype U] [Fintype E] [Fintype O] [∀ o,Fintype (L o)]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (b : ℕ) (first : Fin 2 ≃ {i : I // block i=b}) (axis : Axis K U ≃ J)
    (label : Labels K E L ≃ R) (t : K → ℂ)
    (hown : ∀ i,owner (own label i)=b)
    (hout : ∀ o (i : L o),owner (outgoing label o i)=b+1)
    (hgroup : ∀ o (i j : L o),group (outgoing label o i)=group (outgoing label o j))
    (hscale : Function.Injective scale)
    (hslopes : ∀ i j,group (own label i)=group (own label j) → t i=t j)
    (hdet : ∃ (v : Points K U E → ℂ) (y z : ∀ o,L o → Axis K U → ℂ),
      ∀ F : Tensor K U,Conditions t F → Radial v F →
        (∀ o,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir 0))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir 1))
          (y o) (z o)) → F=0) :
    ∃ v : P I J J R G → ℂ,
      Function.Surjective ((localMatrix (J:=J) (C:=J)
        block owner group scale b).map (eval v)).mulVec := by
  classical
  obtain ⟨v,y,z,hkill⟩ := hdet
  let Y (q : R) (i : Axis K U) : ℂ :=
    match label.symm q with
    | .inl j => ownY (U:=U) j i
    | .inr (.inl j) => v (j,.inl i)
    | .inr (.inr j) => y j.1 j.2 i
  let Z (q : R) (i : Axis K U) : ℂ :=
    match label.symm q with
    | .inl j => ownY (U:=U) j i
    | .inr (.inl j) => v (j,.inr i)
    | .inr (.inr j) => z j.1 j.2 i
  let w : P I J J R G → ℂ := fun q => match q with
    | .inl (.inl (g,i)) => if hi : block i=b then
        ownX (recvSlope label group t) g (first.symm ⟨i,hi⟩) else 0
    | .inl (.inr (_,i)) => if hi : block i=b then dir 0 (first.symm ⟨i,hi⟩) else 0
    | .inr (q,.inl j) => Y q (axis.symm j)
    | .inr (q,.inr j) => Z q (axis.symm j)
  let X (q : R) (l : Fin 2) := eval w (xp block owner group scale q (first l).val)
  have hY (q : R) : (fun i => eval w (yp q (axis i)))=Y q := by
    funext i
    simp [yp,w]
  have hZ (q : R) : (fun i => eval w (zp q (axis i)))=Z q := by
    funext i
    simp [zp,w]
  have hXown (i : K) : X (own label i)=ownX t i := by
    funext l
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hown i,hb,w,H,ownX,recv_own label group t hslopes i]
  have hXout (o : O) (i : L o) (l : Fin 2) :
      X (outgoing label o i) l=scale (outgoing label o i)*dir 0 l := by
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    have hn : b ≠ b+1 := by omega
    simp [X,xp,hout o i,hb,hn,w,H]
  have hYown (i : K) : Y (own label i)=ownY (U:=U) i := by
    funext j
    simp [Y,own]
  have hZown (i : K) : Z (own label i)=ownY (U:=U) i := by
    funext j
    simp [Z,own]
  have hYext (i : E) : Y (external label i)=fun j => v (i,.inl j) := by
    funext j
    simp [Y,external]
  have hZext (i : E) : Z (external label i)=fun j => v (i,.inr j) := by
    funext j
    simp [Z,external]
  have hYout (o : O) (i : L o) : Y (outgoing label o i)=y o i := by
    funext j
    simp [Y,outgoing]
  have hZout (o : O) (i : L o) : Z (outgoing label o i)=z o i := by
    funext j
    simp [Z,outgoing]
  refine ⟨w,ActualLocalMatrixBridge.surj block owner group scale b first axis w ?_⟩
  change ActualLocalMatrixBridge.Test owner group b X
    (fun q i => eval w (yp q (axis i))) (fun q i => eval w (zp q (axis i)))
  have hYY : (fun q i => eval w (yp q (axis i)))=Y := funext hY
  have hZZ : (fun q i => eval w (zp q (axis i)))=Z := funext hZ
  rw [hYY,hZZ]
  intro F hrad hlocal hcross
  have hF : Conditions t F := by
    apply (PairOwnActual.conditions_iff t F).mpr
    constructor
    · intro i d
      simpa only [hYown,hZown] using hrad (own label i) d
    · constructor
      · intro i d
        simpa only [hXown,hZown] using (hlocal (own label i) (hown i)).1 d
      · intro i d
        simpa only [hXown,hYown] using (hlocal (own label i) (hown i)).2 d
  have hR : Radial v F := by
    intro i l
    have H := hrad (external label i) (EvenBorderWitness.unit l)
    rw [hYext,hZext,EvenBorderWitness.eval_first] at H
    exact H
  apply hkill F hF hR
  intro o
  constructor
  · intro i j
    rw [dot_eq_eval]
    by_cases hij : i=j
    · subst j
      simpa only [hYout,hZout] using hrad (outgoing label o i) (dir 0)
    · have hl : outgoing label o j ≠ outgoing label o i := by
        intro H
        have H' := label.injective H
        apply hij
        have h' : (⟨o,j⟩ : Σ r,L r)=⟨o,i⟩ :=
          Sum.inr.inj (Sum.inr.inj H')
        have hj : j=i := by
          injection h'
        exact hj.symm
      have H := hcross (outgoing label o j) (outgoing label o i)
        (hout o j) (hout o i) (hgroup o j i)
      simp only [hYout,hZout,hXout,eval_difference] at H
      exact (mul_eq_zero.mp H).resolve_left
        (sub_ne_zero.mpr (fun he => hl (hscale he)))
  · intro i
    rw [dot_eq_eval]
    simpa only [hYout,hZout] using hrad (outgoing label o i) (dir 1)

/-- The precise final bounded-grid endpoint after all actual local
witnesses have been realized. The unproved schedule-existence
premise remains explicit. -/
theorem bounded_of_local_witnesses (a m n : ℕ)
    (block : Fin a → ℕ) (owner : Fin (SquareWidthAnchors.expected a m) → ℕ)
    (group : Fin (SquareWidthAnchors.expected a m) → G)
    (scale : Fin (SquareWidthAnchors.expected a m) → ℂ)
    (hb : ∀ i,block i<n)
    (hlocal : ∀ b : Fin n,∃ v : P (Fin a) (Fin m) (Fin m)
      (Fin (SquareWidthAnchors.expected a m)) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block owner group scale b.val).map (eval v)).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply GenericSquareGrowth.bounded_of_spans
  exact GroupedPolynomialAssembly.assemble n block owner group scale hb hlocal

#print axioms realize
#print axioms bounded_of_local_witnesses

end ResearchVerification.Friedland.SquareH2.PairLocalRealization
