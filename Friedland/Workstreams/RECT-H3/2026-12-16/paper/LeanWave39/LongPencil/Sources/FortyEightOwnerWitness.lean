import FortyEightOwnerProjector

/-!
For every sublist of at most a candidate forms there are genuine owner
matrices and free parameters realizing the selected rows as distinct
coordinate forms. Owner counts may differ from column to column.
-/
namespace RectangularH3.FortyEight
open Matrix Finset
open scoped Matrix
noncomputable section
variable {n a q : ℕ} {K : Type*} [Field K]

theorem spare_coords (S : Finset (Fin n × Fin q)) (e : S ↪ Fin a)
    (i : Fin n) (p : ℕ) (hp : p+q ≤ a) :
    ∃ g : Fin p ↪ Fin a, ∀ k j (h : (i,j) ∈ S), g k ≠ e ⟨(i,j),h⟩ := by
  classical
  let T := {j : Fin q // (i,j) ∈ S}
  let blocked := univ.image (fun j : T => e ⟨(i,j.val),j.property⟩)
  have hc : blocked.card ≤ q := by
    apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  have hf : Fintype.card (Fin p) ≤ Fintype.card (↥(blockedᶜ)) := by
    rw [Fintype.card_fin,Fintype.card_coe, Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hf
  refine ⟨u.trans (Function.Embedding.subtype _),?_⟩
  intro k j h he
  exact (mem_compl.mp (u k).property) (mem_image.mpr ⟨⟨j,h⟩,mem_univ _,he.symm⟩)

def unitRows {I : Type*} (K : Type*) [Field K] (e : I ↪ Fin a) :
    Matrix I (Fin a) K := of fun i => Pi.single (e i) (1 : K)

theorem unitRows_gram {I : Type*} [DecidableEq I] (K : Type*) [Field K]
    (e : I ↪ Fin a) :
    unitRows K e * (unitRows K e)ᵀ = 1 := by
  ext i j
  change (Pi.single (e i) (1 : K)) ⬝ᵥ (Pi.single (e j) (1 : K)) = _
  rw [dotProduct_single_one,Pi.single_apply,Matrix.one_apply]
  simp [eq_comm]

theorem column_witness (S : Finset (Fin n × Fin q)) (e : S ↪ Fin a)
    (i : Fin n) (p : ℕ) (hp : p+q ≤ a) (K : Type*) [Field K] :
    ∃ (A : Matrix (Fin p) (Fin a) K) (F : Matrix (Fin q) (Fin a) K),
      A*Aᵀ = 1 ∧ F*ownerProjector A = F ∧
      ∀ j (h : (i,j) ∈ S), F j = Pi.single (e ⟨(i,j),h⟩) 1 := by
  classical
  obtain ⟨g,hg⟩ := spare_coords S e i p hp
  let F : Matrix (Fin q) (Fin a) K :=
    of fun j => if h : (i,j) ∈ S then Pi.single (e ⟨(i,j),h⟩) 1 else 0
  have he : F*(unitRows K g)ᵀ = 0 := by
    ext j k
    change (F j) ⬝ᵥ (Pi.single (g k) 1) = 0
    rw [dotProduct_single_one]
    by_cases h : (i,j) ∈ S
    · simp [F,h,hg k j h]
    · simp [F,h]
  refine ⟨unitRows K g,F,unitRows_gram K g,projector_fixed _ _ (unitRows_gram K g) he,?_⟩
  intro j h
  funext w
  simp [F,h]

def selectedRows (S : Finset (Fin n × Fin q)) {R : Type*} (F : Fin n → Matrix (Fin q) (Fin a) R) :
    Matrix S (Fin a) R := of fun x => F x.val.1 x.val.2

theorem list_witness (S : Finset (Fin n × Fin q)) (h : S.card ≤ a)
    (p : Fin n → ℕ) (hp : ∀ i, p i + q ≤ a) (K : Type*) [Field K] :
    ∃ (A : ∀ i, Matrix (Fin (p i)) (Fin a) K) (F : Fin n → Matrix (Fin q) (Fin a) K),
      Function.Surjective (selectedRows S fun i => F i * ownerProjector (A i)).mulVec := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin a) by simpa using h)
  choose A F _ha hx hf using fun i => column_witness S e i (p i) (hp i) K
  have hs : (selectedRows S fun i => F i * ownerProjector (A i)) = unitRows K e := by
    simp_rw [hx]
    ext z j
    exact congrFun (hf z.val.1 z.val.2 z.property) j
  refine ⟨A,F,?_⟩
  rw [hs]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,unitRows_gram K e⟩

#print axioms list_witness
end
end RectangularH3.FortyEight
