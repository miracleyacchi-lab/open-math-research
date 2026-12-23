import FourB9Schedule1059
import FourNativeWitness1059
import FourForeignWitness1059
namespace RectangularH3.Four.Multirow
open Nodal Gale

noncomputable section

abbrev RawLocal1059 := Vars (Fin 4) (Fin 3) RR1059
abbrev RawFull1059 := Vars (Fin 4) BB1059 RR1059

def rawX1059 (z : RawFull1059→ℂ) (p : RR1059) (i : Fin 4) : ℂ := z (p,.inl i)
def rawY1059 (z : RawFull1059→ℂ) (p : RR1059) (j : BB1059) : ℂ :=
  if owner1059 p=j.1 then z (p,.inr j) else 0

def rawBlockEmbed1059 (t : Fin 3) : RawLocal1059↪RawFull1059 where
  toFun := fun (p,u) => match u with
    | .inl i => (p,.inl i)
    | .inr j => (p,.inr (t,j))
  inj' := by
    rintro ⟨p,u⟩ ⟨q,v⟩ h
    rcases u with i|j <;> rcases v with k|l <;> simp_all

def localX1059 (z : RawLocal1059→ℂ) (p : RR1059) (i : Fin 4) : ℂ := z (p,.inl i)
def localY1059 (t : Fin 3) (z : RawLocal1059→ℂ) (p : RR1059) (j : Fin 3) : ℂ :=
  if owner1059 p=t then z (p,.inr j) else 0

def allLocalTests1059 (t : Fin 3) (x : RR1059→Fin 4→ℂ) (y : RR1059→Fin 3→ℂ) : Prop :=
  (∀ i, GaleDirect (fun (_ : Fin 1)=>native1059 t i)
    (fun (_ : Fin 0) (_ : Fin 1)=>0) x y) ∧
  (∀ q : Fin 3, q≠t → GaleDirect (crossFive1059 q t) gammaForeign1059 x y) ∧
  (∀ r : Fin 2, GaleDirect (crossTwo1059 t r) (fun (_ : Fin 1) (_ : Fin 2)=>1) x y)

/-- All masked tests survive simultaneously: same native labels, common
    first-factor list, each physical second-factor block, same global Γ.
    Each finite nonzero test is renamed into the one full raw space. -/
theorem b9_local_common_raw1059 :
    ∃ z : RawFull1059→ℂ, ∀ t, allLocalTests1059 t (rawX1059 z)
      (fun p j => rawY1059 z p (t,j)) := by
  classical
  have hNG (t : Fin 3) (i : Fin 7) : Contact.Generic (fun z : RawLocal1059→ℂ =>
      GaleDirect (fun (_ : Fin 1)=>native1059 t i)
        (fun (_ : Fin 0) (_ : Fin 1)=>0) (localX1059 z) (localY1059 t z)) := by
    exact generic_gale_masked1059 (fun p=>owner1059 p=t) _ _
      (native_single_masked_witness1059 (fun p=>owner1059 p=t) (native1059 t) (native_owner1059 t) i)
  have hFG (t : Fin 3) (q : {q : Fin 3 // q≠t}) :
      Contact.Generic (fun z : RawLocal1059→ℂ =>
        GaleDirect (crossFive1059 q.val t) gammaForeign1059 (localX1059 z) (localY1059 t z)) := by
    exact generic_gale_masked1059 (fun p=>owner1059 p=t) _ _
      (foreign_five_masked_witness1059 (fun p=>owner1059 p=t)
        (native1059 t) (crossFive1059 q.val t) (native_owner1059 t) (crossFive_foreign1059 q.val t q.prop))
  have hTG (t : Fin 3) (r : Fin 2) :
      Contact.Generic (fun z : RawLocal1059→ℂ =>
        GaleDirect (crossTwo1059 t r) (fun (_ : Fin 1) (_ : Fin 2)=>1)
          (localX1059 z) (localY1059 t z)) := by
    exact generic_gale_masked1059 (fun p=>owner1059 p=t) _ _
      (foreign_two_masked_witness1059 (fun p=>owner1059 p=t)
        (native1059 t) (crossTwo1059 t r) (native_owner1059 t) (crossTwo_foreign1059 t r))
  have hLocal (t : Fin 3) : Contact.Generic (fun z : RawLocal1059→ℂ =>
      allLocalTests1059 t (localX1059 z) (localY1059 t z)) := by
    apply ((Contact.generic_forall (hNG t)).and
      ((Contact.generic_forall (hFG t)).and (Contact.generic_forall (hTG t)))).mono
    rintro z ⟨hn,hf,hp⟩
    exact ⟨hn,fun q h=>hf ⟨q,h⟩,hp⟩
  have hFull (t : Fin 3) : Contact.Generic (fun z : RawFull1059→ℂ =>
      allLocalTests1059 t (rawX1059 z) (fun p j=>rawY1059 z p (t,j))) := by
    apply (generic_embedding1059 (rawBlockEmbed1059 t) (hLocal t)).mono
    intro z hz
    exact hz
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ=> (n:ℂ)) Nat.cast_injective
  exact (Contact.generic_forall hFull).nonempty

#print axioms b9_local_common_raw1059
end
end RectangularH3.Four.Multirow
