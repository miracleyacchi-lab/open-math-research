import FortyEightOwnerWitness

/-!
Joint position is a consequence of the freely chosen, disjoint owner
coordinates. The principal open imposes no condition on moving cuts.
-/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial Module
open scoped Matrix
noncomputable section
variable {n a q : ℕ} {K σ : Type*} [Field K]

def asForm {I : Type*} [Fintype I] (v : I → K) : Dual K (I → K) :=
  dotProductBilin K K v

theorem surj_rows_li {I : Type*} [Fintype I]
    (A : Matrix I (Fin a) K) (hs : Function.Surjective A.mulVec) :
    LinearIndependent K (fun i => asForm (A i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨x,hx⟩ := hs (Pi.single i 1)
  have he : (∑ j, c j • asForm (A j)) x = 0 := by rw [hc]; rfl
  rw [LinearMap.sum_apply] at he
  have hv (j : I) : asForm (A j) x = (Pi.single i (1 : K) : I → K) j := congrFun hx j
  simpa [LinearMap.smul_apply,hv,Pi.single_apply] using he

def ownerPlane {p : ℕ} (A : Matrix (Fin p) (Fin a) K) :
    Submodule K (Dual K (Fin a → K)) :=
  (Submodule.span K (Set.range A.row)).dualAnnihilator

theorem owner_member {p : ℕ} (A : Matrix (Fin p) (Fin a) K)
    (F : Matrix (Fin q) (Fin a) K) (j : Fin q) :
    asForm ((F*ownerProjector A) j) ∈ ownerPlane A := by
  rw [ownerPlane,Submodule.mem_dualAnnihilator]
  intro v hv
  apply LinearMap.mem_ker.mp
  refine (show Submodule.span K (Set.range A.row) ≤ (asForm ((F*ownerProjector A) j)).ker
    from ?_) hv
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact LinearMap.mem_ker.mpr (congrFun (congrFun (candidates_kill A F) j) k)

def chosen (p : Fin n → ℕ) {R : Type*} [CommRing R]
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) R)
    (F : Fin n → Matrix (Fin q) (Fin a) R) :=
  fun i => F i * ownerProjector (A i)

def fullForms (p : Fin n → ℕ)
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) K)
    (F : Fin n → Matrix (Fin q) (Fin a) K) :=
  fun i j => asForm (chosen p A F i j)

theorem generic_joint (p : Fin n → ℕ) (hp : ∀ i, p i+q ≤ a)
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) (MvPolynomial σ K))
    (F : Fin n → Matrix (Fin q) (Fin a) (MvPolynomial σ K))
    (free : ∀ (A' : ∀ i, Matrix (Fin (p i)) (Fin a) K)
      (F' : Fin n → Matrix (Fin q) (Fin a) K),
      ∃ x : σ → K, (∀ i, (A i).map (eval x) = A' i) ∧
        (∀ i, (F i).map (eval x) = F' i)) :
    Contact.Generic (fun x : σ → K => Joint a
      (fullForms p (fun i => (A i).map (eval x)) (fun i => (F i).map (eval x)))) := by
  classical
  let M := chosen p A F
  have fmap (x : σ → K) (i : Fin n) :
      (M i).map (eval x) = (F i).map (eval x) * ownerProjector ((A i).map (eval x)) := by
    unfold M chosen
    rw [Matrix.map_mul,projector_map]
  have one (S : Finset (Fin n × Fin q)) : Contact.Generic
      (fun x : σ → K => S.card ≤ a → Function.Surjective ((selectedRows S M).map (eval x)).mulVec) := by
    by_cases h : S.card ≤ a
    · obtain ⟨A',F',hh⟩ := list_witness S h p hp K
      obtain ⟨x,hA,hF⟩ := free A' F'
      have he : (selectedRows S M).map (eval x) = selectedRows S (chosen p A' F') := by
        change selectedRows S (fun i => (M i).map (eval x)) = _
        simp_rw [fmap,hA,hF]
        rfl
      change Function.Surjective (selectedRows S (chosen p A' F')).mulVec at hh
      rw [← he] at hh
      exact (Contact.generic_surjective _ ⟨x,hh⟩).mono fun _ hx _ => hx
    · exact ⟨1,one_ne_zero,fun _ _ e => (h e).elim⟩
  apply (Contact.generic_forall one).mono
  intro x hx S hs
  have hI := surj_rows_li _ (hx S hs)
  change LinearIndependent K (fun s : S => asForm (((M s.val.1).map (eval x)) s.val.2)) at hI
  simp_rw [fmap] at hI
  exact hI

#print axioms generic_joint
#print axioms owner_member
end
end RectangularH3.FortyEight
