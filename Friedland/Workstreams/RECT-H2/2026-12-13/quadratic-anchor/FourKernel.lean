import Four
namespace Friedland.Binary.Four
open Matrix

theorem xor_lt {w x y : ℕ} (hx : x<base w) (hy : y<base w) : x ^^^ y < base w := by
  have h := Nat.mod_lt (x ^^^ y) (Nat.two_pow_pos w)
  rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  exact h

theorem pair_lt {w x y : ℕ} (hx : x<base w) (hy : y<base w) :
    x+(y <<< w)<base (w+w) := by
  have e := Nat.mul_le_mul_right (base w) hy
  rw [Nat.succ_mul] at e
  unfold base at *
  rw [Nat.shiftLeft_eq,pow_add]
  omega

theorem bin_lt (a b c : ℕ) (P : Table) (k : ℕ) :
    bin a b c P k<base (a*(b*c)+a*(b*c)) := by
  unfold bin
  dsimp only
  split <;> apply pair_lt <;> apply xor_lt <;> exact row_lt ..

theorem left_bit {x y w : ℕ} (hx : x<base w) (j : Fin w) :
    (x+(y <<< w)).testBit (finSumFinEquiv (.inl j : Fin w ⊕ Fin w)).val = x.testBit j.val := by
  change (x+(y <<< w)).testBit j.val=_
  have h := w_bit w (x+(y <<< w)) 0 j j.isLt
  rw [(w_pair _ _ _ hx).1,mul_zero,zero_add] at h
  exact h.symm

theorem right_bit {x y w : ℕ} (hx : x<base w) (j : Fin w) :
    (x+(y <<< w)).testBit (finSumFinEquiv (.inr j : Fin w ⊕ Fin w)).val = y.testBit j.val := by
  change (x+(y <<< w)).testBit (w+j.val)=_
  rw [← Nat.testBit_shiftRight,(w_pair _ _ _ hx).2]

variable {n m : ℕ}
def re (X Y : Matrix (Fin m) (Fin n) ℤ) := X-Y
def im (X Y Z : Matrix (Fin m) (Fin n) ℤ) := Z-X-2 • Y
def double (X Y Z : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m × Fin 2) (Fin n ⊕ Fin n) ℤ :=
  fun i s => match s with
  | .inl j => if i.2=0 then re X Y i.1 j else -im X Y Z i.1 j
  | .inr j => if i.2=0 then im X Y Z i.1 j else re X Y i.1 j-im X Y Z i.1 j

def mat (a b c r : ℕ) (P : Table) :=
  double (jac a b c r P.a0) (jac a b c r P.a1) (jac a b c r P.both)

theorem entry (a b c r : ℕ) (P : Table) (i : Fin (r*(a+(b+c)))) (t : Fin 2)
    (s : Fin (a*(b*c)) ⊕ Fin (a*(b*c))) :
    coeff (bin a b c P (finProdFinEquiv (i,t)).val) (finSumFinEquiv s).val =
      (mat a b c r P (i,t) s:F) := by
  have hi : t.val<2 := t.isLt
  have e : (finProdFinEquiv (i,t)).val=t.val+2*i.val := rfl
  have hx := row_lt a b c P.a0 i.val
  have hy := row_lt a b c P.a1 i.val
  have hz := row_lt a b c P.both i.val
  unfold coeff bin
  simp only [e,Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt hi,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have ht : t=0 ∨ t=1 := by omega
  rcases ht with rfl|rfl <;> rcases s with j|j <;>
    simp only [Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false,
      left_bit (xor_lt hx hy),left_bit (xor_lt hx hz),right_bit (xor_lt hx hy),
      right_bit (xor_lt hx hz),Nat.testBit_xor,mat,double,re,im,Matrix.sub_apply,
      Matrix.smul_apply,jac] <;>
    cases (row a b c P.a0 i.val).testBit j.val <;>
    cases (row a b c P.a1 i.val).testBit j.val <;>
    cases (row a b c P.both i.val).testBit j.val <;> decide

theorem kernel (a b c r : ℕ) (P : Table) (l op : ℕ)
    (hw : 0<a*(b*c)) (hc : check a b c r P l op=true)
    (v : Fin (a*(b*c)) ⊕ Fin (a*(b*c)) → F)
    (hv : ((mat a b c r P).map (Int.castRingHom F)).mulVec v=0) : v=0 := by
  let e : Fin (a*(b*c)) ⊕ Fin (a*(b*c)) ≃ Fin (a*(b*c)+a*(b*c)) := finSumFinEquiv
  let v' := v ∘ e.symm
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,grouped,← Nat.mul_assoc r (a+(b+c)) 2] at hc
  obtain ⟨⟨_,hm⟩,hs⟩ := hc
  have H : v'=0 := by
    apply detect v' (by omega) _ l _ op hm _ hs
    intro i hi
    rw [row_at _ _ (bin_lt a b c P) _ _ _ hi,zero_add]
    obtain ⟨⟨u,t⟩,he⟩ := finProdFinEquiv.surjective
      (⟨i,hi⟩ : Fin (r*(a+(b+c))*2))
    have he' : (finProdFinEquiv (u,t)).val=i := congrArg Fin.val he
    rw [← he']
    refine Eq.trans ?_ (congrFun hv (u,t))
    unfold value
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v',Function.comp_apply,Equiv.symm_apply_apply]
    exact congrArg (· * v j) (entry a b c r P u t j)
  funext i
  simpa only [v',Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun H (e i)
end Friedland.Binary.Four
