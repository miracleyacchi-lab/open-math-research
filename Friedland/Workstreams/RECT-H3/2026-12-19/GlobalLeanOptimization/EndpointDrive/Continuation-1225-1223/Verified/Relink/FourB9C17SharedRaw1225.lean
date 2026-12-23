import FourNativeEight1225
import FourB9C17Schedule1225
import FourNativeWitness1059

namespace RectangularH3.Four.Multirow
open Nodal Gale
noncomputable section

abbrev RawL17 := Vars (Fin 4) (Fin 3) RR17
abbrev RawF17 := Vars (Fin 4) BB17 RR17

def rawX17 (z : RawF17→ℂ) (p : RR17) (i : Fin 4) : ℂ := z (p,.inl i)
def rawY17 (z : RawF17→ℂ) (p : RR17) (j : BB17) : ℂ :=
  if owner17 p=j.1 then z (p,.inr j) else 0

def rawEmbed17 (t : Fin 3) : RawL17↪RawF17 where
  toFun := fun (p,u)=>match u with
    | .inl i => (p,.inl i)
    | .inr j => (p,.inr (t,j))
  inj' := by
    rintro ⟨p,u⟩ ⟨q,v⟩ h
    rcases u with i|j <;> rcases v with k|l <;> simp_all

def localX17 (z : RawL17→ℂ) (p : RR17) (i : Fin 4) : ℂ := z (p,.inl i)
def localY17 (t : Fin 3) (z : RawL17→ℂ) (p : RR17) (j : Fin 3) : ℂ :=
  if owner17 p=t then z (p,.inr j) else 0

def otherTests17 (t : Fin 3) (x : RR17→Fin 4→ℂ) (y : RR17→Fin 3→ℂ) : Prop :=
  Fin.lastCases
    (GaleDirect (baseEight17.trans base17) gammaEight1225 x y ∧
      GaleDirect (extraFour17.trans extra17) (fun (_ : Fin 1) (_ : Fin 4)=>1) x y)
    (fun q=>GaleDirect ((baseFive17 q).trans base17) gammaForeign1059 x y ∧
      GaleDirect ((extraTwo17 q).trans extra17) (fun (_ : Fin 1) (_ : Fin 2)=>1) x y)
    t

def tests17 (t : Fin 3) (x : RR17→Fin 4→ℂ) (y : RR17→Fin 3→ℂ) : Prop :=
  (∀ i : Fin 7, GaleDirect (fun (_ : Fin 1)=>native17 t i)
    (fun (_ : Fin 0) (_ : Fin 1)=>0) x y) ∧ otherTests17 t x y

theorem local_common_raw17 : ∃ z : RawF17→ℂ, ∀ t,
    tests17 t (rawX17 z) (fun p j=>rawY17 z p (t,j)) := by
  classical
  have hNative (t : Fin 3) (i : Fin 7) : Contact.Generic (fun z : RawL17→ℂ=>
      GaleDirect (fun (_ : Fin 1)=>native17 t i)
        (fun (_ : Fin 0) (_ : Fin 1)=>0) (localX17 z) (localY17 t z)) :=
    generic_gale_masked1059 (fun p=>owner17 p=t) _ _
      (native_single_masked_witness1059 _ (native17 t) (native_owner17 t) i)
  have hFive (q : Fin 2) : Contact.Generic (fun z : RawL17→ℂ=>
      GaleDirect ((baseFive17 q).trans base17) gammaForeign1059 (localX17 z) (localY17 q.castSucc z)) :=
    generic_gale_masked1059 (fun p=>owner17 p=q.castSucc) _ _
      (foreign_five_masked_witness1059 _ (native17 q.castSucc) _ (native_owner17 q.castSucc) (base_five_foreign17 q))
  have hTwo (q : Fin 2) : Contact.Generic (fun z : RawL17→ℂ=>
      GaleDirect ((extraTwo17 q).trans extra17) (fun (_ : Fin 1) (_ : Fin 2)=>1)
        (localX17 z) (localY17 q.castSucc z)) :=
    generic_gale_masked1059 (fun p=>owner17 p=q.castSucc) _ _
      (foreign_two_masked_witness1059 _ (native17 q.castSucc) _ (native_owner17 q.castSucc) (extra_two_foreign17 q))
  have hEight : Contact.Generic (fun z : RawL17→ℂ=>
      GaleDirect (baseEight17.trans base17) gammaEight1225 (localX17 z) (localY17 2 z)) :=
    generic_gale_masked1059 (fun p=>owner17 p=2) _ _
      (foreign_eight_masked_witness1225 _ (native17 2) (Sum.inr 7) _ (native_owner17 2)
        extra_native_owner17 extra_native_disjoint17 base_eight_foreign17)
  have hFour : Contact.Generic (fun z : RawL17→ℂ=>
      GaleDirect (extraFour17.trans extra17) (fun (_ : Fin 1) (_ : Fin 4)=>1)
        (localX17 z) (localY17 2 z)) :=
    generic_gale_masked1059 (fun p=>owner17 p=2) _ _
      (foreign_four_masked_witness1225 _ (native17 2) (Sum.inr 7) _ (native_owner17 2)
        extra_native_owner17 extra_native_disjoint17 extra_four_foreign17)
  have hOther (t : Fin 3) : Contact.Generic (fun z : RawL17→ℂ=>
      otherTests17 t (localX17 z) (localY17 t z)) := by
    refine Fin.lastCases ?_ (fun q=>?_) t
    · exact hEight.and hFour
    · simpa only [otherTests17, Fin.lastCases_castSucc] using (hFive q).and (hTwo q)
  have hLocal (t : Fin 3) : Contact.Generic (fun z : RawL17→ℂ=>
      tests17 t (localX17 z) (localY17 t z)) :=
    (Contact.generic_forall (hNative t)).and (hOther t)
  have hFull (t : Fin 3) : Contact.Generic (fun z : RawF17→ℂ=>
      tests17 t (rawX17 z) (fun p j=>rawY17 z p (t,j))) := by
    apply (generic_embedding1059 (rawEmbed17 t) (hLocal t)).mono
    intro z hz
    exact hz
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  exact (Contact.generic_forall hFull).nonempty

#print axioms local_common_raw17
end
end RectangularH3.Four.Multirow
