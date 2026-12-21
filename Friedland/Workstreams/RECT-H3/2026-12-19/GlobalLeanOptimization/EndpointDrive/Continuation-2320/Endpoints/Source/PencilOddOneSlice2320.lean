import PencilWideRank
import SliceOpen
import PacketTarget

namespace RectangularH3.ShortPencil.Wide
open MvPolynomial RectangularH3.Packet
open scoped BigOperators
noncomputable section

/-- Pencil pairs plus one ordinary slice, all at the same raw list of pair
factors. Only the *owners* must be disjoint across blocks: ordinary third
arms of every label are available to every block. -/
theorem grid_pairs_one_2320 {s d m k n r u : ℕ} (hs : 0<s)
    (hmarks : n*(2*s+1)+u≤r) (hext : need s d m k≤r-(2*s+1))
    (huA : u≤2*s+1+d) (huB : u≤2*s+1+d+(2*m+k))
    (hu : (2*s+1+d-u)*(2*s+1+d+(2*m+k)-u)≤r-u) :
    GridSpan (2*s+1+d) (2*s+1+d+(2*m+k)) (2*n+1) r := by
  classical
  let a := 2*s+1+d
  let b := a+(2*m+k)
  obtain ⟨q⟩ : Nonempty (((Fin n × Head s) ⊕ Fin u) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Head] using hmarks)
  let qp (g : Fin n) : Head s ↪ Fin r :=
    ⟨fun i => q (.inl (g,i)),fun i j hh => (Prod.mk.inj (Sum.inl.inj (q.injective hh))).2⟩
  let qo : Fin u ↪ Fin r :=
    ⟨fun i => q (.inr i),fun i j hh => Sum.inr.inj (q.injective hh)⟩
  let A : Axis s d ≃ Fin a := Fintype.equivFinOfCardEq (by simp [Axis,Head,a])
  let B : ColAxis s d m k ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simp [ColAxis,Axis,Head,Extra,b,a,Nat.mul_comm])
  let Cc : Option (Fin n × Bool) ≃ Fin (2*n+1) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm,Nat.add_comm])
  let F : Boundary.PairVar a b r ≃ Var s d m k r :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr A.symm B.symm)
  let mo := Boundary.sliceMatrix a b qo
  let mo' := mo.map (rename F)
  have ho : ∃ p : Var s d m k r → ℂ, Function.Surjective (mo'.map (eval p)).mulVec := by
    obtain ⟨v,hv⟩ := Boundary.one_slice qo huA huB hu
    refine ⟨v ∘ F.symm,?_⟩
    have he : (mo'.map (eval (v ∘ F.symm))) = mo.map (eval v) := by
      ext i j
      simp [mo', Matrix.map_apply,eval_rename,Function.comp_def]
    rwa [he]
  have hpO := Contact.generic_surjective mo' ho
  have hpP := Contact.generic_forall (fun g : Fin n =>
    Contact.generic_surjective (localMatrix (d:=d) (m:=m) (k:=k) (qp g))
      (slice hs (qp g) hext))
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨p,hp,hop⟩ := (hpP.and hpO).nonempty
  let x : ListOf r a := fun t i => p (t,.inl (A.symm i))
  let y : ListOf r b := fun t j => p (t,.inr (B.symm j))
  let zw (q0 : (Fin n × Head s) ⊕ Fin u) (l : Fin (2*n+1)) : ℂ :=
    match q0, Cc.symm l with
    | .inl (g,i), some (g',v) => if g'=g then pencil i v else 0
    | .inr _, none => 1
    | _, _ => 0
  let z : ListOf r (2*n+1) := Function.extend q zw (fun _ _ => 0)
  let S := tangentRows x y z
  let P (g : Fin n) (Y : Row s d m k → ℂ) : Ambient a b (2*n+1) :=
    fun w => match Cc.symm w.2.2 with
      | some (g',v) => if g'=g then Y (A.symm w.1,B.symm w.2.1,v) else 0
      | none => 0
  let O (Y : Fin a × Fin b → ℂ) : Ambient a b (2*n+1) :=
    fun w => if Cc.symm w.2.2=none then Y (w.1,w.2.1) else 0
  have hzP (g : Fin n) (i : Head s) : z (qp g i)=zw (.inl (g,i)) :=
    q.injective.extend_apply _ _ (.inl (g,i))
  have hzO (i : Fin u) : z (qo i)=zw (.inr i) :=
    q.injective.extend_apply _ _ (.inr i)
  have hP (g : Fin n) (j : Col s d m k r) :
      P g (((localMatrix (qp g)).map (eval p)).col j) ∈ S := by
    rcases j with (⟨i,v|v⟩|⟨i,v⟩)
    · convert first_mem x y z (qp g i) (e (A v)) using 1
      funext ⟨a',b',l⟩
      have h : A.symm a'=v ↔ a'=A v := A.symm_apply_eq
      rcases he : Cc.symm l with _|⟨g',w⟩
      · simp [P,he,box,hzP,zw]
      · by_cases hg : g'=g <;> by_cases hh : a'=A v <;>
          simp [P,he,hg,hh,h,box,hzP,zw,localMatrix,e,y]
    · convert middle_mem x y z (qp g i) (e (B v)) using 1
      funext ⟨a',b',l⟩
      have h : B.symm b'=v ↔ b'=B v := B.symm_apply_eq
      rcases he : Cc.symm l with _|⟨g',w⟩
      · simp [P,he,box,hzP,zw]
      · by_cases hg : g'=g <;> by_cases hh : b'=B v <;>
          simp [P,he,hg,hh,h,box,hzP,zw,localMatrix,e,x]
    · convert last_mem x y z i (e (Cc (some (g,v)))) using 1
      funext ⟨a',b',l⟩
      have h : l=Cc (some (g,v)) ↔ Cc.symm l=some (g,v) := Cc.symm_apply_eq.symm
      rcases he : Cc.symm l with _|⟨g',w⟩
      · simp [P,he,box,e,h]
      · by_cases hg : g'=g <;> by_cases hh : w=v <;>
          simp [P,he,hg,hh,h,box,localMatrix,e,x,y,Prod.ext_iff]
  have hO (j : Boundary.SliceCol a b r u) :
      O ((mo'.map (eval p)).col j) ∈ S := by
    rcases j with (⟨i,v|v⟩|i)
    · convert first_mem x y z (qo i) (e v) using 1
      funext ⟨a',b',l⟩
      rcases he : Cc.symm l with _|⟨g',w⟩
      · by_cases hh : a'=v <;>
          simp [O,he,box,hzO,zw,mo',mo,Boundary.sliceMatrix,e,y,hh,F]
      · simp [O,he,box,hzO,zw]
    · convert middle_mem x y z (qo i) (e v) using 1
      funext ⟨a',b',l⟩
      rcases he : Cc.symm l with _|⟨g',w⟩
      · by_cases hh : b'=v <;>
          simp [O,he,box,hzO,zw,mo',mo,Boundary.sliceMatrix,e,x,hh,F]
      · simp [O,he,box,hzO,zw]
    · convert last_mem x y z i (e (Cc none)) using 1
      funext ⟨a',b',l⟩
      have h : l=Cc none ↔ Cc.symm l=none := Cc.symm_apply_eq.symm
      rcases he : Cc.symm l with _|⟨g',w⟩
      · simp [O,he,box,mo',mo,Boundary.sliceMatrix,e,x,y,h,F]
      · simp [O,he,box,e,h]
  have hPt (g : Fin n) (Y : Row s d m k → ℂ) : P g Y ∈ S := by
    let M := (localMatrix (d:=d) (qp g)).map (eval p)
    obtain ⟨v,rfl⟩ := hp g Y
    have h : P g (M.mulVec v) = ∑ j, v j • P g (M.col j) := by
      funext w
      rcases hw : Cc.symm w.2.2 with _|⟨g',b'⟩
      · simp [P,hw,Finset.sum_apply]
      · by_cases hh : g'=g
        · simp only [P,hw,hh,if_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
            Matrix.mulVec_apply,dotProduct,Matrix.col_apply]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · simp [P,hw,hh,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (hP g j)
  have hOt (Y : Fin a × Fin b → ℂ) : O Y ∈ S := by
    let M := mo'.map (eval p)
    obtain ⟨v,rfl⟩ := hop Y
    have h : O (M.mulVec v) = ∑ j, v j • O (M.col j) := by
      funext w
      by_cases hw : Cc.symm w.2.2=none
      · simp only [O,hw,if_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
          Matrix.mulVec_apply,dotProduct,Matrix.col_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [O,hw,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (hO j)
  have hTop : S=⊤ := by
    apply top_unique
    intro T _
    have h : T = (∑ g : Fin n, P g (fun (i,j,v) => T (A i,B j,Cc (some (g,v))))) +
        O (fun (i,j) => T (i,j,Cc none)) := by
      funext w
      have hC := Cc.apply_symm_apply w.2.2
      rcases hw : Cc.symm w.2.2 with _|⟨g',b'⟩
      · rw [hw] at hC
        simp [P,O,hw,Finset.sum_apply,hC]
      · rw [hw] at hC
        simp [P,O,hw,Finset.sum_apply,hC]
    rw [h]
    exact S.add_mem (S.sum_mem fun g _ => hPt g (fun (i,j,v) => T (A i,B j,Cc (some (g,v)))))
      (hOt (fun (i,j) => T (i,j,Cc none)))
  exact grid_of_complex (complex_of_top _ _ _ hTop)

#print axioms grid_pairs_one_2320
end
end RectangularH3.ShortPencil.Wide
