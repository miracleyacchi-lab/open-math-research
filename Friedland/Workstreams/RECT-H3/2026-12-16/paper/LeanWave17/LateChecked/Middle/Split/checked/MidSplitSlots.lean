import MidMaskReceiver
namespace RectangularH3.Packet.Split
noncomputable section
variable {E e k K n D : ℕ} {V : Type} [Fintype V]

def join (l : V → Fin E) (h : E≤e) (hn : n≤e) : V ⊕ Fin n → Fin e :=
  Sum.elim (fun i => (l i).castLE h) (fun i => ⟨e-1-i.val,by omega⟩)

def weights (w : V → ℕ) (D : ℕ) : V ⊕ Fin n → ℕ :=
  Sum.elim w (fun _ => D)

theorem join_load (l : V → Fin E) (w : V → ℕ)
    (h : E≤e) (hn : n≤e) (hcap : ∀ t, load l w t ≤ K)
    (hh : K≤k) (hD : n=0 ∨ D+1≤k) (hc : E+n≤e ∨ K+(D+1)≤k)
    (z : Fin e) : load (join l h hn) (weights w D) z ≤ k := by
  classical
  let lhs := fun x : V => (l x).castLE h
  let rhs := fun i : Fin n => (⟨e-1-i.val,by omega⟩ : Fin e)
  have hl : load lhs w z ≤ (if z.val < E then K else 0) := by
    split
    next hz =>
      let zz : Fin E := ⟨z.val,hz⟩
      let T := {x // lhs x=z}
      let U := {x // l x=zz}
      let f : T → U := fun x => ⟨x.val,Fin.ext (by
        have hx := congrArg Fin.val x.property;exact hx)⟩
      have hi : Function.Injective f := fun _ _ hx => by have hval := congrArg Subtype.val hx; exact Subtype.ext hval
      let C : U → ℕ := fun x => w x.val+1
      calc
        load lhs w z = ∑ x : T, C (f x) := rfl
        _ = ∑ x ∈ Finset.univ.image f, C x := (Finset.sum_image hi.injOn).symm
        _ ≤ ∑ x, C x := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (by intros; omega)
        _ ≤ K := hcap zz
    next hz =>
      have hzero : IsEmpty {x // lhs x=z} := ⟨fun x => hz (by
        rw [← x.property];exact (l x.val).isLt)⟩
      simp [load]
  have hr : load rhs (fun _ => D) z ≤ (if e≤z.val+n then D+1 else 0) := by
    let T := {i // rhs i=z}
    split
    · have hsub : Subsingleton T := by
        constructor
        rintro ⟨i,hi⟩ ⟨j,hj⟩
        have hij := congrArg Fin.val (hi.trans hj.symm)
        change e-1-i.val=e-1-j.val at hij
        have heq : i=j := Fin.ext (by omega)
        exact Subtype.ext heq
      have hc' : Fintype.card T≤1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      unfold load
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hc').trans (by rw [one_mul])
    next hz =>
      have hzero : IsEmpty {i // rhs i=z} := ⟨fun ⟨i,hi⟩ => hz (by
        rw [← hi];change e≤e-1-i.val+n;omega)⟩
      simp [load]
  have heq : load (join l h hn) (weights w D) z =
      load lhs w z + load rhs (fun _ => D) z := by
    unfold load
    rw [← (Equiv.subtypeSum (p:=fun x => join l h hn x=z)).symm.sum_comp,
      Fintype.sum_sum_type]
    rfl
  rw [heq]
  split_ifs at hl hr <;> omega

end
#print axioms join_load
end RectangularH3.Packet.Split
