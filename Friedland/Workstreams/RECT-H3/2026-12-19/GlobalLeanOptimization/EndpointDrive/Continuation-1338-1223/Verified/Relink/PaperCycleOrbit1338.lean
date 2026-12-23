import PaperCycleDet1338
namespace RectangularH3.EvenDivisor
open Matrix Equiv
open scoped BigOperators Classical
noncomputable section

def cycleClass1338 {I : Type*} [Fintype I] (p : Equiv.Perm I) (i : I) : Finset I :=
  Finset.univ.filter (p.SameCycle i)

theorem cycleClass_nonempty1338 {I : Type*} [Fintype I] (p : Equiv.Perm I) (i : I) :
    (cycleClass1338 p i).Nonempty := by
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.refl p i⟩⟩

def cycleRep1338 {I : Type*} [Fintype I] [LinearOrder I] (p : Equiv.Perm I) (i : I) : I :=
  (cycleClass1338 p i).min' (cycleClass_nonempty1338 p i)

theorem cycleRep_mem1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (i : I) : p.SameCycle i (cycleRep1338 p i) := by
  have hh := Finset.min'_mem (cycleClass1338 p i) (cycleClass_nonempty1338 p i)
  change cycleRep1338 p i ∈ cycleClass1338 p i at hh
  simpa only [cycleClass1338,Finset.mem_filter,Finset.mem_univ,true_and] using hh

theorem cycleRep_eq_iff1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (i j : I) :
    cycleRep1338 p i=cycleRep1338 p j ↔ p.SameCycle i j := by
  constructor
  · intro h
    exact (cycleRep_mem1338 p i).trans ((h ▸ cycleRep_mem1338 p j).symm)
  · intro h
    have he : cycleClass1338 p i=cycleClass1338 p j := by
      ext x
      simp only [cycleClass1338,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hx=>h.symm.trans hx,fun hx=>h.trans hx⟩
    unfold cycleRep1338
    congr 1

theorem cycleRep_shift1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (i : I) :
    cycleRep1338 p (p i)=cycleRep1338 p i := by
  apply (cycleRep_eq_iff1338 p _ _).mpr
  exact (show p.SameCycle i (p i) from ⟨1,by simp⟩).symm

def cycleBlockPerm1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (j : I) : Equiv.Perm {i // cycleRep1338 p i=j} :=
  p.subtypePerm (fun x=>by rw [cycleRep_shift1338])

theorem cycleBlock_pow1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (j : I) (x : {i // cycleRep1338 p i=j}) (n : ℕ) :
    (((cycleBlockPerm1338 p j)^n) x).val=(p^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply]
    change p ((((cycleBlockPerm1338 p j)^n) x).val)=_
    rw [ih]

theorem cycleBlock_transitive1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Equiv.Perm I) (j : I) (x y : {i // cycleRep1338 p i=j}) :
    ∃ n : ℕ,((cycleBlockPerm1338 p j)^n) x=y := by
  have h : p.SameCycle x.val y.val := (cycleRep_eq_iff1338 p _ _).mp (x.property.trans y.property.symm)
  obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
  exact ⟨n,Subtype.ext ((cycleBlock_pow1338 p j x n).trans hn)⟩

/-- One nonempty component, including a fixed point. -/
theorem cycle_det_one_orbit1338 {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Nonempty I] (p : Perm I) (u : I→R)
    (hcycle : ∀ i j, ∃ n : ℕ,(p^n) i=j) :
    (cycleColumnMatrix1338 p u).det=1+Equiv.Perm.sign p • ∏ i,u i := by
  classical
  cases subsingleton_or_nontrivial I with
  | inl hsub =>
    let : Subsingleton I := hsub
    let i : I := Classical.choice inferInstance
    let : Unique I := ⟨⟨i⟩,fun _=>Subsingleton.elim _ _⟩
    have hp : p=1 := Equiv.ext (fun j=>Subsingleton.elim _ _)
    rw [Matrix.det_unique,hp]
    simp [cycleColumnMatrix1338]
  | inr hnon =>
    let : Nontrivial I := hnon
    apply cycle_det_two_terms1338 p u _ hcycle
    intro i hi
    obtain ⟨j,hj⟩:=exists_ne i
    obtain ⟨n,hn⟩:=hcycle i j
    have hpw (n : ℕ) : (p^n) i=i := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hi]
    exact hj (hn.symm.trans (hpw n))

#print axioms cycleBlock_transitive1338
#print axioms cycle_det_one_orbit1338
end
end RectangularH3.EvenDivisor
