import PencilWideRank
import MatchingSliceBudget
import PacketTarget

namespace RectangularH3.ShortPencil.Wide
open MvPolynomial RectangularH3.Packet
open scoped BigOperators
noncomputable section

/-- Pencil pairs and a three-plane matching block on one raw pair list.
The matching perturbations are internal to its three planes; pencil marks
have zero motion. All ordinary third arms are available on every plane. -/
theorem grid_pairs_matching_three_2342 {s d m k n r u : ℕ} (hs : 0<s)
    (hmarks : n*(2*s+1)+3*u≤r) (hext : need s d m k≤r-(2*s+1))
    (huA : 2*u≤2*s+1+d) (huB : 2*u≤2*s+1+d+(2*m+k))
    (hu : (2*s+1+d-u)*(2*s+1+d+(2*m+k)-u)-u*u≤r-2*u) :
    GridSpan (2*s+1+d) (2*s+1+d+(2*m+k)) (2*n+3) r := by
  classical
  let a := 2*s+1+d
  let b := a+(2*m+k)
  obtain ⟨q⟩ : Nonempty (((Fin n × Head s) ⊕ (Fin 3 × Fin u)) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Head] using hmarks)
  let qp (g : Fin n) : Head s ↪ Fin r :=
    ⟨fun i => q (.inl (g,i)),fun i j hh => (Prod.mk.inj (Sum.inl.inj (q.injective hh))).2⟩
  let qo : (Fin 3 × Fin u) ↪ Fin r :=
    ⟨fun i => q (.inr i),fun i j hh => Sum.inr.inj (q.injective hh)⟩
  let A : Axis s d ≃ Fin a := Fintype.equivFinOfCardEq (by simp [Axis,Head,a])
  let B : ColAxis s d m k ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simp [ColAxis,Axis,Head,Extra,b,a,Nat.mul_comm])
  let Cc : ((Fin n × Bool) ⊕ Fin 3) ≃ Fin (2*n+3) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm,Nat.add_comm])
  let F : Boundary.PairVar a b r ≃ Var s d m k r :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr A.symm B.symm)
  let mb (g : Fin 3) := Boundary.Matching.block qo (by decide) g
  let mo (g : Fin 3) := Boundary.Matching.matrix (a:=a) (b:=b) (mb g)
  let mo' (g : Fin 3) := (mo g).map (rename F)
  have ho (g : Fin 3) : ∃ p : Var s d m k r → ℂ, Function.Surjective ((mo' g).map (eval p)).mulVec := by
    obtain ⟨v,hv⟩ := Boundary.Matching.one_matching_slice (mb g) huA huB hu
    refine ⟨v ∘ F.symm,?_⟩
    have he : ((mo' g).map (eval (v ∘ F.symm))) = (mo g).map (eval v) := by
      ext i j
      simp [mo', Matrix.map_apply,eval_rename,Function.comp_def]
    rwa [he]
  have hpO := Contact.generic_forall (fun g : Fin 3 =>
    Contact.generic_surjective (mo' g) (ho g))
  have hpP := Contact.generic_forall (fun g : Fin n =>
    Contact.generic_surjective (localMatrix (d:=d) (m:=m) (k:=k) (qp g))
      (slice hs (qp g) hext))
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨p,hp,hop⟩ := (hpP.and hpO).nonempty
  let x : ListOf r a := fun t i => p (t,.inl (A.symm i))
  let y : ListOf r b := fun t j => p (t,.inr (B.symm j))
  let zw (q0 : (Fin n × Head s) ⊕ (Fin 3 × Fin u)) (l : Fin (2*n+3)) : ℂ :=
    match q0, Cc.symm l with
    | .inl (g,i), .inl (g',v) => if g'=g then pencil i v else 0
    | .inr (g,_), .inr g' => if g'=g then 1 else 0
    | _, _ => 0
  let vw (q0 : (Fin n × Head s) ⊕ (Fin 3 × Fin u)) : Coords (2*n+3) :=
    q0.elim (fun _ => 0) (fun (g,i) => (i.val : ℂ) • e (Cc (.inr ((finRotate 3).symm g))))
  let z : ListOf r (2*n+3) := Function.extend q zw (fun _ _ => 0)
  let dz : ListOf r (2*n+3) := Function.extend q vw (fun _ _ => 0)
  let S := Boundary.Matching.thirdLimit x y z dz
  let P (g : Fin n) (Y : Row s d m k → ℂ) : Ambient a b (2*n+3) :=
    fun w => match Cc.symm w.2.2 with
      | .inl (g',v) => if g'=g then Y (A.symm w.1,B.symm w.2.1,v) else 0
      | .inr _ => 0
  let O (g : Fin 3) (Y : Fin a × Fin b → ℂ) : Ambient a b (2*n+3) :=
    fun w => if Cc.symm w.2.2=Sum.inr g then Y (w.1,w.2.1) else 0
  have hzP (g : Fin n) (i : Head s) : z (qp g i)=zw (.inl (g,i)) :=
    q.injective.extend_apply _ _ (.inl (g,i))
  have hzO (g : Fin 3) (i : Fin u) : z (qo (g,i))=e (Cc (.inr g)) := by
    rw [show z (qo (g,i))=zw (.inr (g,i)) from q.injective.extend_apply _ _ (.inr (g,i))]
    funext l
    have h : l=Cc (.inr g) ↔ Cc.symm l=Sum.inr g := Cc.symm_apply_eq.symm
    rcases he : Cc.symm l with _|g'
    · simp [zw,e,h,he]
    · simp [zw,e,h,he]
  have hvO (g : Fin 3) (i : Fin u) : dz (qo (finRotate 3 g,i))=(i.val : ℂ) • e (Cc (.inr g)) := by
    rw [show dz (qo (finRotate 3 g,i))=vw (.inr (finRotate 3 g,i)) from
      q.injective.extend_apply _ _ (.inr (finRotate 3 g,i))]
    simp [vw]
  have hcross (g : Fin 3) (i j : Fin u) :
      box (x (qo (finRotate 3 g,i))) (y (qo (finRotate 3 g,j))) (e (Cc (.inr g))) ∈ S := by
    by_cases h : i=j
    · subst j
      exact Boundary.Matching.ordinary x y z dz _ _
    have hh : (i.val : ℂ) ≠ (j.val : ℂ) := by
      intro he
      apply h
      exact Fin.ext (by exact_mod_cast he)
    apply Boundary.Matching.crossed x y z dz _ _ _ _ (sub_ne_zero.mpr hh)
    · rw [hzO,hzO]
    · rw [hvO,hvO,sub_smul]
  have hP (g : Fin n) (j : Col s d m k r) :
      P g (((localMatrix (qp g)).map (eval p)).col j) ∈ S := by
    rcases j with (⟨i,v|v⟩|⟨i,v⟩)
    · convert Boundary.Matching.owner_left x y z dz (qp g i) (e (A v)) using 1
      funext ⟨a',b',l⟩
      have h : A.symm a'=v ↔ a'=A v := A.symm_apply_eq
      cases he : Cc.symm l
      case inr => simp [P,he,box,hzP,zw]
      case inl v' =>
        obtain ⟨g',w⟩ := v'
        by_cases hg : g'=g <;> by_cases hh : a'=A v <;>
          simp [P,he,hg,hh,h,box,hzP,zw,localMatrix,e,y]
    · convert Boundary.Matching.owner_right x y z dz (qp g i) (e (B v)) using 1
      funext ⟨a',b',l⟩
      have h : B.symm b'=v ↔ b'=B v := B.symm_apply_eq
      cases he : Cc.symm l
      case inr => simp [P,he,box,hzP,zw]
      case inl v' =>
        obtain ⟨g',w⟩ := v'
        by_cases hg : g'=g <;> by_cases hh : b'=B v <;>
          simp [P,he,hg,hh,h,box,hzP,zw,localMatrix,e,x]
    · convert Boundary.Matching.ordinary x y z dz i (e (Cc (Sum.inl (g,v)))) using 1
      funext ⟨a',b',l⟩
      have h : l=Cc (Sum.inl (g,v)) ↔ Cc.symm l=Sum.inl (g,v) := Cc.symm_apply_eq.symm
      cases he : Cc.symm l
      case inr => simp [P,he,box,e,h]
      case inl v' =>
        obtain ⟨g',w⟩ := v'
        by_cases hg : g'=g <;> by_cases hh : w=v <;>
          simp [P,he,hg,hh,h,box,localMatrix,e,x,y,Prod.ext_iff]
  have hO (g : Fin 3) (j : Boundary.Matching.At a b r u) :
      O g (((mo' g).map (eval p)).col j) ∈ S := by
    have heq (l : Fin (2*n+3)) : l=Cc (.inr g) ↔ Cc.symm l=Sum.inr g := Cc.symm_apply_eq.symm
    rcases j with (⟨i,v|v⟩|i)|⟨i,j⟩
    · convert Boundary.Matching.owner_left x y z dz (qo (g,i)) (e v) using 1
      funext ⟨a',b',l⟩
      by_cases hh : a'=v <;> by_cases hl : Cc.symm l=Sum.inr g <;>
        simp [O,box,hzO,mo',mo,Boundary.Matching.matrix,Boundary.Matching.owners,mb,
          Boundary.Matching.block,Boundary.sliceMatrix,e,y,hh,hl,heq,F]
    · convert Boundary.Matching.owner_right x y z dz (qo (g,i)) (e v) using 1
      funext ⟨a',b',l⟩
      by_cases hh : b'=v <;> by_cases hl : Cc.symm l=Sum.inr g <;>
        simp [O,box,hzO,mo',mo,Boundary.Matching.matrix,Boundary.Matching.owners,mb,
          Boundary.Matching.block,Boundary.sliceMatrix,e,x,hh,hl,heq,F]
    · convert Boundary.Matching.ordinary x y z dz i (e (Cc (.inr g))) using 1
      funext ⟨a',b',l⟩
      by_cases hl : Cc.symm l=Sum.inr g <;>
        simp [O,box,mo',mo,Boundary.Matching.matrix,Boundary.sliceMatrix,e,x,y,hl,heq,F]
    · convert hcross g i j using 1
      funext ⟨a',b',l⟩
      by_cases hl : Cc.symm l=Sum.inr g <;>
        simp [O,box,mo',mo,Boundary.Matching.matrix,mb,Boundary.Matching.block,e,x,y,hl,heq,F]
  have hPt (g : Fin n) (Y : Row s d m k → ℂ) : P g Y ∈ S := by
    let M := (localMatrix (d:=d) (qp g)).map (eval p)
    obtain ⟨v,rfl⟩ := hp g Y
    have h : P g (M.mulVec v) = ∑ j, v j • P g (M.col j) := by
      funext w
      cases hw : Cc.symm w.2.2
      case inr => simp [P,hw,Finset.sum_apply]
      case inl v' =>
        obtain ⟨g',b'⟩ := v'
        by_cases hh : g'=g
        · simp only [P,hw,hh,if_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
            Matrix.mulVec_apply,dotProduct,Matrix.col_apply]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · simp [P,hw,hh,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (hP g j)
  have hOt (g : Fin 3) (Y : Fin a × Fin b → ℂ) : O g Y ∈ S := by
    let M := (mo' g).map (eval p)
    obtain ⟨v,rfl⟩ := hop g Y
    have h : O g (M.mulVec v) = ∑ j, v j • O g (M.col j) := by
      funext w
      by_cases hw : Cc.symm w.2.2=Sum.inr g
      · simp only [O,hw,if_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
          Matrix.mulVec_apply,dotProduct,Matrix.col_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [O,hw,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (hO g j)
  have hTop : S=⊤ := by
    apply top_unique
    intro T _
    have h : T = (∑ g : Fin n, P g (fun (i,j,v) => T (A i,B j,Cc (.inl (g,v))))) +
        ∑ g : Fin 3, O g (fun (i,j) => T (i,j,Cc (.inr g))) := by
      funext w
      have hC := Cc.apply_symm_apply w.2.2
      rcases hw : Cc.symm w.2.2 with ⟨g',b'⟩|g'
      · rw [hw] at hC
        simp [P,O,hw,Finset.sum_apply,hC]
      · rw [hw] at hC
        simp [P,O,hw,Finset.sum_apply,hC]
    rw [h]
    exact S.add_mem (S.sum_mem fun g _ => hPt g (fun (i,j,v) => T (A i,B j,Cc (.inl (g,v)))))
      (S.sum_mem fun g _ => hOt g (fun (i,j) => T (i,j,Cc (.inr g))))
  obtain ⟨η,_,hη⟩ := Boundary.Matching.exists_top hTop
  exact grid_of_complex (complex_of_top _ _ _ hη)

#print axioms grid_pairs_matching_three_2342
end
end RectangularH3.ShortPencil.Wide
