import ResearchVerification.Friedland.SquareH2.PackedProduct

/-! Rectangular, modulus-1009 version of the checked packed row product.
The input digits and externally generated row coefficients are not trusted. -/
namespace ResearchVerification.Friedland.SquareH2.PackedRectangular1009

open Matrix
open scoped BigOperators
open PackedProduct (packNat pack_sum decode_pack)

def base (k : ℕ) : ℕ := 1016064*k+2

def packedMatrix {m n : ℕ} (rows : Array ℕ) : Matrix (Fin m) (Fin n) (ZMod 1009) :=
  fun i j => (((rows[i.val]?.getD 0 / 1009^j.val) % 1009 : ℕ) : ZMod 1009)

theorem no_carry {m k n : ℕ} (L : Matrix (Fin m) (Fin k) (ZMod 1009))
    (U : Matrix (Fin k) (Fin n) (ZMod 1009)) (i : Fin m) (j : Fin n) :
    (∑ t,(L i t).val*(U t j).val)<base k := by
  have H : (∑ t : Fin k,(L i t).val*(U t j).val) ≤
      ∑ _ : Fin k,(1016064 : ℕ) := by
    apply Finset.sum_le_sum
    intro t _
    have hl : (L i t).val ≤ 1008 := by
      have h := ZMod.val_lt (L i t)
      omega
    have hu : (U t j).val ≤ 1008 := by
      have h := ZMod.val_lt (U t j)
      omega
    exact Nat.mul_le_mul hl hu
  have hsum : (∑ _ : Fin k,(1016064 : ℕ)) = k*1016064 := by simp
  rw [hsum] at H
  unfold base
  omega

def rowSum {m k : ℕ} (L : Matrix (Fin m) (Fin k) (ZMod 1009))
    (uCode : Fin k → ℕ) (i : Fin m) : ℕ :=
  ∑ t,(L i t).val*uCode t

def rowCheck {m k n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 1009))
    (L : Matrix (Fin m) (Fin k) (ZMod 1009))
    (uCode : Fin k → ℕ) (i : Fin m) : Prop :=
  (Nat.digitsAppend (base k) n (rowSum L uCode i)).map (fun x => x%1009)=
    List.ofFn (fun j => (M i j).val)

theorem row_sound {m k n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 1009))
    (L : Matrix (Fin m) (Fin k) (ZMod 1009))
    (U : Matrix (Fin k) (Fin n) (ZMod 1009)) (uCode : Fin k → ℕ)
    (hc : ∀ t,uCode t=packNat (base k) (fun j => (U t j).val))
    (i : Fin m) (hr : rowCheck M L uCode i) :
    ∀ j,M i j=(L*U) i j := by
  let v : Fin n → ℕ := fun j => ∑ t,(L i t).val*(U t j).val
  have hp : rowSum L uCode i=packNat (base k) v := by
    unfold rowSum
    simp_rw [hc]
    exact pack_sum (base k) (fun t => (L i t).val) (fun t j => (U t j).val)
  have hb : 1<base k := by unfold base; omega
  have hd : Nat.digitsAppend (base k) n (packNat (base k) v)=List.ofFn v :=
    decode_pack _ hb v (no_carry L U i)
  unfold rowCheck at hr
  rw [hp,hd,List.map_ofFn] at hr
  have hfun : (fun j : Fin n => v j%1009)=(fun j => (M i j).val) :=
    List.ofFn_injective hr
  intro j
  have hval : (M i j).val=v j%1009 := (congrFun hfun j).symm
  have hmod : M i j=(v j : ZMod 1009) := by
    apply ZMod.val_injective 1009
    rw [hval,ZMod.val_natCast]
  rw [hmod]
  change ((∑ t : Fin k,(L i t).val*(U t j).val : ℕ) : ZMod 1009)=(L*U) i j
  simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,Matrix.mul_apply]

#print axioms row_sound

end ResearchVerification.Friedland.SquareH2.PackedRectangular1009
