import MatchingSliceBudget

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
open scoped BigOperators
noncomputable section

/-- A cycle of even many matching slices and one ordinary slice on disjoint
owner labels, evaluated at one common list of pair factors. -/
theorem grid_matching_and_singleton_0005 {a b n r t u : ℕ}
    (hn : 2 ≤ n) (ha : 2*t ≤ a) (hb : 2*t ≤ b)
    (hslots : n*t+u ≤ r) (hbudget : (a-t)*(b-t)-t*t ≤ r-2*t)
    (hua : u ≤ a) (hub : u ≤ b) (hu : (a-u)*(b-u) ≤ r-u) :
    GridSpan a b (n+1) r := by
  classical
  obtain ⟨q⟩ : Nonempty (((Fin n × Fin t) ⊕ Fin u) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  let qp : (Fin n × Fin t) ↪ Fin r :=
    ⟨fun i => q (.inl i), fun i j h => Sum.inl.inj (q.injective h)⟩
  let qo : Fin u ↪ Fin r :=
    ⟨fun i => q (.inr i), fun i j h => Sum.inr.inj (q.injective h)⟩
  let C : Option (Fin n) ≃ Fin (n+1) :=
    Fintype.equivFinOfCardEq (by simp [Nat.add_comm])
  let M (g : Fin n) := matrix (a:=a) (b:=b) (block qp hn g)
  let N := sliceMatrix a b qo
  have hp := Contact.generic_forall (fun g : Fin n =>
    Contact.generic_surjective (M g) (one_matching_slice (block qp hn g) ha hb hbudget))
  have ho := Contact.generic_surjective N (one_slice qo hua hub hu)
  have : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k:ℂ)) Nat.cast_injective
  obtain ⟨p,hp,ho⟩ := (hp.and ho).nonempty
  let x := leftRaw p
  let y := rightRaw p
  let z : ListOf r (n+1) := Function.extend q
    (fun s => s.elim (fun gi => axis (C (some gi.1))) (fun _ => axis (C none))) (fun _ => 0)
  let v : ListOf r (n+1) := Function.extend q
    (fun s => s.elim (fun gi => (gi.2.val:ℂ) • axis (C (some ((finRotate n).symm gi.1))))
      (fun _ => 0)) (fun _ => 0)
  let S := thirdLimit x y z v
  have hz (g : Fin n) (i : Fin t) : z (qp (g,i)) = axis (C (some g)) :=
    q.injective.extend_apply _ _ (.inl (g,i))
  have hzO (i : Fin u) : z (qo i) = axis (C none) :=
    q.injective.extend_apply _ _ (.inr i)
  have hv (g : Fin n) (i : Fin t) :
      v (qp (finRotate n g,i)) = (i.val:ℂ) • axis (C (some g)) := by
    change Function.extend q _ _ (q (.inl (finRotate n g,i))) = _
    rw [q.injective.extend_apply]
    simp
  have cross (g : Fin n) (i j : Fin t) :
      box (x (qp (finRotate n g,i))) (y (qp (finRotate n g,j))) (axis (C (some g))) ∈ S := by
    by_cases h : i=j
    · subst j; exact ordinary x y z v _ _
    have he : (i.val:ℂ) ≠ (j.val:ℂ) := fun h' => h (Fin.ext (by exact_mod_cast h'))
    apply crossed _ _ _ _ _ _ _ _ (sub_ne_zero.mpr he)
    · rw [hz,hz]
    · rw [hv,hv,sub_smul]
  have hP (g : Fin n) (j : At a b r t) :
      placeSlice (C (some g)) (fun ij => eval p (M g ij j)) ∈ S := by
    rcases j with (⟨i,w|w⟩|s)|⟨i,j⟩
    · have h := owner_left x y z v (qp (g,i)) (axis w)
      rw [hz] at h
      convert h using 1
      funext ij
      by_cases he : ij.1 = w <;>
        simp [placeSlice,M,matrix,sliceMatrix,owners,block,box,axis,he,y,rightRaw,eq_comm]
    · have h := owner_right x y z v (qp (g,i)) (axis w)
      rw [hz] at h
      convert h using 1
      funext ij
      by_cases he : ij.2.1 = w <;>
        simp [placeSlice,M,matrix,sliceMatrix,owners,block,box,axis,he,x,leftRaw,eq_comm]
    · convert ordinary x y z v s (axis (C (some g))) using 1
      funext w
      simp [placeSlice,M,matrix,sliceMatrix,box,x,y,leftRaw,rightRaw,mul_assoc]
    · convert cross g i j using 1
      funext w
      simp [placeSlice,M,matrix,block,box,x,y,leftRaw,rightRaw,mul_assoc]
  have hO (j : SliceCol a b r u) :
      placeSlice (C none) (fun ij => eval p (N ij j)) ∈ S := by
    rcases j with ⟨i,w|w⟩|s
    · have h := owner_left x y z v (qo i) (axis w)
      rw [hzO] at h
      convert h using 1
      funext ij
      by_cases he : ij.1 = w <;>
        simp [placeSlice,N,sliceMatrix,box,axis,he,y,rightRaw,eq_comm]
    · have h := owner_right x y z v (qo i) (axis w)
      rw [hzO] at h
      convert h using 1
      funext ij
      by_cases he : ij.2.1 = w <;>
        simp [placeSlice,N,sliceMatrix,box,axis,he,x,leftRaw,eq_comm]
    · convert ordinary x y z v s (axis (C none)) using 1
      funext w
      simp [placeSlice,N,sliceMatrix,box,x,y,leftRaw,rightRaw,mul_assoc]
  have hgen {J : Type} [Fintype J]
      (g : Fin (n+1)) (T : Matrix (Fin a × Fin b) J (MvPolynomial (PairVar a b r) ℂ))
      (hs : Function.Surjective (T.map (eval p)).mulVec)
      (hc : ∀ j, placeSlice g (fun ij => eval p (T ij j)) ∈ S)
      (w : Fin a × Fin b → ℂ) : placeSlice g w ∈ S := by
    obtain ⟨k,rfl⟩ := hs w
    have hEq : placeSlice g ((T.map (eval p)).mulVec k) =
        ∑ j, k j • placeSlice g (fun ij => eval p (T ij j)) := by
      funext ij
      simp only [placeSlice,Matrix.mulVec_apply_eq_sum,Matrix.map_apply,Finset.sum_mul,
          Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hEq]
    exact S.sum_mem fun j _ => S.smul_mem _ (hc j)
  have hh (g : Fin (n+1)) (w : Fin a × Fin b → ℂ) : placeSlice g w ∈ S := by
    obtain ⟨i,rfl⟩ := C.surjective g
    rcases i with _|i
    · exact hgen _ N ho hO w
    · exact hgen _ (M i) (hp i) (hP i) w
  have htop : S = ⊤ := by
    apply top_unique
    intro T _
    have he : T = ∑ g : Fin (n+1), placeSlice g (fun ij => T (ij.1,ij.2,g)) := by
      funext w
      simp [placeSlice,axis,Finset.sum_apply,mul_ite]
    rw [he]
    exact S.sum_mem fun g _ => hh _ _
  obtain ⟨ε,_,he⟩ := exists_top htop
  exact grid_of_complex (complex_of_top _ _ _ he)

#print axioms grid_matching_and_singleton_0005
end
end RectangularH3.Boundary.Matching
