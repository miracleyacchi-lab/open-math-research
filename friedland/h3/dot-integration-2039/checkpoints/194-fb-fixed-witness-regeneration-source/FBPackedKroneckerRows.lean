import FBSpreadPackedDigitsV2

/- Exact row-level checker for the selected outer-product columns. It
   checks a radix encoding of a Kronecker row, not an unrelated matrix.
   All carries are explicitly excluded by true per-digit upper bounds. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators

theorem pack_flat_outer {d g:Nat} (B:Nat) (e:Fin d×Fin g≃Fin (d*g))
    (read:∀j,(e j).val=j.1.val*g+j.2.val) (u:Fin d→Nat) (v:Fin g→Nat) :
    packNat B (fun j=>u (e.symm j).1*v (e.symm j).2)=
      packNat (B^g) u*packNat B v := by
  unfold packNat
  calc
    (∑ j:Fin (d*g),u (e.symm j).1*v (e.symm j).2*B^j.val) =
        ∑ ij:Fin d×Fin g,u ij.1*v ij.2*B^(ij.1.val*g+ij.2.val) := by
      rw [←Equiv.sum_comp e (fun j:Fin (d*g)=>u (e.symm j).1*v (e.symm j).2*B^j.val)]
      simp only [Equiv.symm_apply_apply,read]
    _ = (∑ i:Fin d,u i*(B^g)^i.val)*(∑ j:Fin g,v j*B^j.val) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [pow_add,←pow_mul,Nat.mul_comm i.val g]
      ac_rfl

theorem pack_entry_plus_multiple {n:Nat} (B p:Nat) (a q:Fin n→Nat) :
    packNat B (fun i=>a i+p*q i)=packNat B a+p*packNat B q := by
  unfold packNat
  simp only [Nat.add_mul,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_assoc]

/-- The actual selected outer row can be checked against the same frozen
    inverse matrix with a single packed equality. Only ordinary low-base
    digit encodings of the actual two projected vectors, matrix row, and
    quotient are needed.  The conclusion is modular equality of the
    literal entries, not necessarily equality of chosen representatives. -/
theorem compact_outer_row_mod {d g:Nat} (B p U0 V0 A0 Q0 UR VR AR QR:Nat)
    (e:Fin d×Fin g≃Fin (d*g)) (read:∀j,(e j).val=j.1.val*g+j.2.val)
    (pos:0<B) (u0:0<U0) (v0:0<V0) (a0:0<A0) (q0:0<Q0)
    (outerCap:(U0-1)*(V0-1)<B) (rhsCap:A0-1+p*(Q0-1)<B)
    (test:spreadDigits U0 (B^g) d UR*spreadDigits V0 B g VR =
      spreadDigits A0 B (d*g) AR+p*spreadDigits Q0 B (d*g) QR) :
    ∀j:Fin (d*g),
      (radixDigit U0 UR (e.symm j).1*radixDigit V0 VR (e.symm j).2)%p=
        radixDigit A0 AR j%p := by
  let u:Fin d→Nat:=radixDigit U0 UR
  let v:Fin g→Nat:=radixDigit V0 VR
  let a:Fin (d*g)→Nat:=radixDigit A0 AR
  let q:Fin (d*g)→Nat:=radixDigit Q0 QR
  have hu:∀i,u i≤U0-1 := by
    intro i
    have z:=Nat.mod_lt (UR/U0^i.val) u0
    change (UR/U0^i.val)%U0≤U0-1
    omega
  have hv:∀i,v i≤V0-1 := by
    intro i
    have z:=Nat.mod_lt (VR/V0^i.val) v0
    change (VR/V0^i.val)%V0≤V0-1
    omega
  have ha:∀i,a i≤A0-1 := by
    intro i
    have z:=Nat.mod_lt (AR/A0^i.val) a0
    change (AR/A0^i.val)%A0≤A0-1
    omega
  have hq:∀i,q i≤Q0-1 := by
    intro i
    have z:=Nat.mod_lt (QR/Q0^i.val) q0
    change (QR/Q0^i.val)%Q0≤Q0-1
    omega
  have hL:∀j:Fin (d*g),u (e.symm j).1*v (e.symm j).2<B := by
    intro j
    exact lt_of_le_of_lt (Nat.mul_le_mul (hu _) (hv _)) outerCap
  have hR:∀j:Fin (d*g),a j+p*q j<B := by
    intro j
    exact lt_of_le_of_lt (Nat.add_le_add (ha j) (Nat.mul_le_mul_left p (hq j))) rhsCap
  have ht:packNat B (fun j=>u (e.symm j).1*v (e.symm j).2)=packNat B (fun j=>a j+p*q j) := by
    rw [pack_flat_outer B e read,pack_entry_plus_multiple]
    simpa only [spreadDigits_eq_pack,u,v,a,q] using test
  have he:=packNat_inj pos _ _ hL hR ht
  intro j
  change (u (e.symm j).1*v (e.symm j).2)%p=a j%p
  rw [congrFun he j,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

#print axioms pack_flat_outer
#print axioms pack_entry_plus_multiple
#print axioms compact_outer_row_mod
end RectangularH3.FBOriginalV24
