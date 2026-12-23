import GeneralS1BentProfiles1059
import Mathlib.LinearAlgebra.Vandermonde
namespace RectangularH3.GeneralS1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def bentLabels1059 {q m : ℕ} (hq : 3≤q) (e : Fin m↪J) : J⊕Fin m ↪ J×Fin q :=
 ⟨Sum.elim (fun j=>(j,⟨0,by omega⟩)) (fun i=>(e i,⟨1,by omega⟩)), by
   intro i j h
   rcases i with i|i <;> rcases j with j|j
   · exact congrArg Sum.inl (congrArg Prod.fst h)
   · have h' := congrArg (fun p : J×Fin q=>p.2.val) h
     change 0=1 at h'
     omega
   · have h' := congrArg (fun p : J×Fin q=>p.2.val) h
     change 1=0 at h'
     omega
   · exact congrArg Sum.inr (e.injective (congrArg Prod.fst h))⟩

/-- All n first marks and m≤q+1 distinct second marks at one
original pair configuration are simultaneously Gale independent. -/
theorem bent_gale1059 {q m : ℕ} (hq : 3≤q) (hm : m≤q+1)
    (σ : Equiv.Perm J) (t : J→ℂ) (e : Fin m↪J)
    (hti : Function.Injective t)
    (x : J×Fin q→Fin (q+1)→ℂ)
    (ho : OwnerSupport (by omega : 0<q) σ x)
    (he : ExtraProfile1059 (by omega : 1<q) t x) :
    GaleDirect (bentLabels1059 hq e) (fun (_ : Fin 1) (_ : J⊕Fin m)=>1) x ownerY := by
  intro F hF hsum
  have hFirst (j : J) : Ann x ownerY (j,⟨0,by omega⟩) (F (.inl j)) := hF (.inl j)
  have hExtra (i : Fin m) : Ann x ownerY (e i,⟨1,by omega⟩) (F (.inr i)) := hF (.inr i)
  have hStar (j : J) : F (.inl j) (.inr ())=0 := ho j _ (hFirst j) _ (by simp)
  have hMom (i : Fin m) := (he (e i) _ (hExtra i)).1
  have hZeroMom (k : Fin m) :
      ∑ i : Fin m,F (.inr i) (.inr ()) 0*(t (e i))^k.val=0 := by
    have h := hsum 0 (.inr ()) (Fin.castLE hm k)
    simp only [one_mul,Fintype.sum_sum_type] at h
    have h' : ∑ i : Fin m,F (.inr i) (.inr ()) (Fin.castLE hm k)=0 := by
      simpa [hStar] using h
    rw [←h']
    apply Finset.sum_congr rfl
    intro i _
    exact (hMom i (Fin.castLE hm k)).symm
  have hc : (fun i : Fin m=>F (.inr i) (.inr ()) 0)=0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hti.comp e.injective) hZeroMom
  have hZero (i : Fin m) : F (.inr i)=0 := by
    apply (he (e i) _ (hExtra i)).2
    funext k
    rw [hMom,show F (.inr i) (.inr ()) 0=0 from congrFun hc i]
    simp
  have hsum' (r : Fin 1) (b : J⊕Unit) (a : Fin (q+1)) :
      ∑ j : J, (1:ℂ)*F (.inl j) b a=0 := by
    have h := hsum r b a
    simpa [Fintype.sum_sum_type,hZero] using h
  have hFirstZero := gale_of_owner_support1015 (by omega : 0<q) σ x ho
    (fun j=>F (.inl j)) hFirst hsum'
  intro p
  rcases p with j|i
  · exact hFirstZero j
  · exact hZero i

theorem exists_bent_gale1059 {q m : ℕ} (hq : 3≤q) (hm : m≤q+1)
    (σ : Equiv.Perm J) (t : J→ℂ) (e : Fin m↪J)
    (hti : Function.Injective t) (htnz : ∀ i,t i≠0)
    (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i) :
    ∃ x : J×Fin q→Fin (q+1)→ℂ, ∃ s : J⊕Fin m ↪ J×Fin q,
      GaleDirect s (fun (_ : Fin 1) (_ : J⊕Fin m)=>1) x ownerY := by
  obtain ⟨x,ho,he⟩ := exists_bent_profiles1059 hq σ t hti htnz hmove hcycle
  exact ⟨x,bentLabels1059 hq e,bent_gale1059 hq hm σ t e hti x ho he⟩

#print axioms bent_gale1059
#print axioms exists_bent_gale1059
end RectangularH3.GeneralS1
