import ProjectiveAssembly

/-! A simultaneous geometric witness for PROJECTIVE_RECORD §4, all input
columns for one output.  The frame is literally one global matrix, reindexed
by the column charts.  The retained owners and all evaluations coexist with
that choice. Only the two visit embeddings and scalar size bounds are inputs. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K H J D L : Type*} [Field K]
  {A P T B U : J → Type*}

abbrev Raw (H L D : Type*) (A T U : J → Type*) :=
  (D × (Option H ⊕ L)) ⊕ (Σ j, U j × (A j ⊕ T j))

def full (K D : Type*) [Field K] (U : J → Type*)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (j : J) : Matrix D (Charts A P T B j) (MvPolynomial (Raw H L D A T U) K) :=
  of fun d z => X (.inl (d,Equiv.sumCongr (aa j) (tt j) z))

def rawOwner (K H L D : Type*) [Field K] (A T U : J → Type*) (j : J) :
    U j → A j ⊕ T j → MvPolynomial (Raw H L D A T U) K :=
  fun u t => X (.inr ⟨j,u,t⟩)

theorem free_chart (K D : Type*) [Field K] (U : J → Type*)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (j : J) :
    FreePair (base (full K D U aa tt j)) (rawOwner K H L D A T U j) := by
  classical
  intro G y
  let M : Matrix D (Charts A P T B j) K := joinMatrix G 0 0
  let e : Charts A P T B j ≃ Option H ⊕ L := Equiv.sumCongr (aa j) (tt j)
  let l : U j × (A j ⊕ T j) ↪ (Σ j, U j × (A j ⊕ T j)) :=
    ⟨fun p => ⟨j,p⟩,by intro p q h; exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq⟩
  let w : Raw H L D A T U → K := Sum.elim (fun p => M p.1 (e.symm p.2))
    (Function.extend l (fun p => y p.1 p.2) 0)
  have hm : (full K D U aa tt j).map (eval w) = M := by
    ext d z
    change eval w (X (.inl (d,e z))) = M d z
    rw [eval_X]
    change M d (e.symm (e z)) = M d z
    rw [Equiv.symm_apply_apply]
  refine ⟨w,?_,?_⟩
  · have he : (base (full K D U aa tt j)).map (eval w) =
        base ((full K D U aa tt j).map (eval w)) := by
      ext d z
      cases z <;> rfl
    rw [he,hm]
    exact base_joinMatrix _ _ _
  · funext u t
    dsimp only [rawOwner]
    rw [eval_X]
    exact l.injective.extend_apply (fun p => y p.1 p.2) 0 (u,t)

variable [Fintype H] [Fintype J] [Fintype D]
  [∀ j, Fintype (A j)] [∀ j, Fintype (P j)] [∀ j, Fintype (T j)]
  [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]

/-- The conclusion includes all input owner ranks, not only the
absence of a nonzero list.  The rows F_j in this theorem are the same
frame F with permuted coordinates. -/
theorem shared_record (K : Type*) [Field K] [Infinite K]
    (U : J → Type*) [∀ j, Fintype (U j)]
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (ea : H → H ↪ J) (et : L → D × H ↪ J)
    (ha : ∀ h i, ∃ p : P (ea h i), aa (ea h i) (.inr p) = some h)
    (ht : ∀ l d i, ∃ b : B (et l (d,i)), tt (et l (d,i)) (.inr b) = l)
    (hd : 1 ≤ Fintype.card D)
    (hsize : ∀ j, Fintype.card D ≤ Fintype.card (A j)+Fintype.card (T j))
    (hu : ∀ j, Fintype.card (U j) ≤ Fintype.card (A j)+Fintype.card (T j))
    (hc : ∀ j, (Fintype.card (A j)+Fintype.card (U j))*(Fintype.card D-1)+1 ≤
      (Fintype.card (A j)+Fintype.card (T j))*Fintype.card D) :
    ∃ F : Matrix D (Option H ⊕ L) K, ∃ w : J → H → K,
      ∃ x : ∀ j, U j ⊕ B j → Charts A P T B j → K,
        FullEval w ∧ (∀ j, Function.Surjective (of (x j)).mulVec) ∧
        NoList (fun j => of fun d z => F d (Equiv.sumCongr (aa j) (tt j) z)) x aa tt w := by
  classical
  obtain ⟨w,hw⟩ := (evaluation_open K H J).nonempty
  obtain ⟨r,hr⟩ := (Contact.generic_forall (fun j =>
    generic_tests _ _ (free_chart K D U aa tt j) hd (hsize j) (hu j) (hc j))).nonempty
  choose v hv using fun j => hr j (fun b => batch et j (tt j (.inr b)))
  let G : Matrix D (Option H ⊕ L) K := of fun d z => r (.inl (d,z))
  let x (j : J) := liftOwners (P j)
    (fun u t => eval r (rawOwner K H L D A T U j u t)) (v j)
  refine ⟨G,fun j i => w (j,i),x,hw,fun j => (hv j).owner_rank,?_⟩
  apply no_list _ _ _ _ _ hw ea et ha ht
  intro j
  have he : (full K D U aa tt j).map (eval r) =
      (of fun d z => G d (Equiv.sumCongr (aa j) (tt j) z)) := by
    ext d z
    simp [full,G]
  rw [← he]
  exact hv j

#print axioms shared_record
end
end RectangularH3.Projective
