import Selected
namespace Friedland.Binary.Clip16

def embed (i : Fin 2640) : Fin 2816 :=
  ⟨i.val+16*(i.val/256+1),by omega⟩

theorem inj : Function.Injective embed := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [embed] at e
  omega

def segment (x i : ℕ) := (x >>> (272*i+16)) % (1 <<< 256)
def clip (x : ℕ) := catRows 256 (segment x) 11 0 % (1 <<< 2640)

theorem trunc_lt (x k : ℕ) : x%(1 <<< k) < base k := by
  simp only [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem small (x : ℕ) : clip x < base 2640 := trunc_lt _ _

theorem at_bit (x : ℕ) (i : Fin 2640) :
    (clip x).testBit i.val=x.testBit (embed i).val := by
  have fs (j) : segment x j<base 256 := by
    simp only [segment,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  let y := catRows 256 (segment x) 11 0
  have e := w_bit 256 y (i.val/256) (i.val%256) (by omega)
  rw [Nat.div_add_mod] at e
  have h₀ : word 256 y (i.val/256)=segment x (i.val/256) := by
    unfold y
    rw [row_at _ _ fs _ _ _ (by omega),zero_add]
  have ht : i.val%256<256 := by omega
  have he : 272*(i.val/256)+16+i.val%256 = (embed i).val := by
    simp only [embed];omega
  rw [h₀] at e
  simp only [segment,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,ht,
    decide_true,Bool.true_and,Nat.testBit_shiftRight,he] at e
  simpa only [clip,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and]
    using e.symm

def marked (q : ℕ) := decide (∀ i : Fin 11, word 272 q i.val % (2^16)=2^16-1)

theorem cover (q : ℕ) (hc : marked q=true) (j : Fin 2816) :
    q.testBit j.val=true ∨ ∃ i,embed i=j := by
  by_cases h : j.val%272<16
  · left
    have e := of_decide_eq_true hc (⟨j.val/272,by omega⟩ : Fin 11)
    have f := congrArg (fun x : ℕ => x.testBit (j.val%272)) e
    change (word 272 q (j.val/272) % (2^16)).testBit (j.val%272) =
      (2^16-1:ℕ).testBit (j.val%272) at f
    simpa only [Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,
      Nat.testBit_two_pow_sub_one,w_bit _ _ _ _ (show j.val%272<272 by omega),Nat.div_add_mod] using f
  right
  refine ⟨⟨j.val-16*(j.val/272+1),by omega⟩,Fin.ext ?_⟩
  simp only [embed]
  omega

theorem clipped_value (v : Fin 2816 → F) (q x : ℕ) (hc : marked q=true)
    (hq : ∀ l : Fin 2816,q.testBit l.val=true → v l=0) :
    value (v ∘ embed) (clip x) = value v x := by
  unfold value
  simp only [Function.comp_apply,coeff,at_bit]
  rw [← Finset.sum_image (f:=fun i : Fin 2816 => (if x.testBit i.val then (1:F) else 0)*v i)
    (g:=embed) inj.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rcases cover q hc j with e|⟨i,rfl⟩
  · rw [hq j e,mul_zero]
  · exact (hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
end Friedland.Binary.Clip16
