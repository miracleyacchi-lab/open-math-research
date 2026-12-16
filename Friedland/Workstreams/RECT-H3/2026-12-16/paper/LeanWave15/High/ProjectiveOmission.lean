import ProjectiveDual

/-! PROJECTIVE_RECORD §3: adjoin the omitted anchor variables and private
tail directions.  Each new owner is a genuine vector on the original axes.
No independent formal value is assigned to its projected image. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K A P T B U D : Type*} [Field K]

abbrev Expanded (A P T B : Type*) := (A ⊕ P) ⊕ (T ⊕ B)

/-- Restrict a quotient projection to the coordinates left after omission. -/
def base (F : Matrix D (Expanded A P T B) K) : Matrix D (A ⊕ T) K :=
  of fun d j => j.elim (fun a => F d (.inl (.inl a))) (fun t => F d (.inr (.inl t)))

/-- Prescribe remaining coordinates and the two omitted blocks. -/
def join (x : A ⊕ T → K) (p : P → K) (q : B → K) : Expanded A P T B → K :=
  Sum.elim (Sum.elim (fun a => x (.inl a)) p) (Sum.elim (fun t => x (.inr t)) q)

def joinMatrix (G : Matrix D (A ⊕ T) K) (g : P → D → K) (h : B → D → K) :
    Matrix D (Expanded A P T B) K := of fun d => join (G d) (fun p => g p d) (fun b => h b d)

omit [Field K] in
theorem base_joinMatrix (G : Matrix D (A ⊕ T) K) (g : P → D → K) (h : B → D → K) :
    base (joinMatrix G g h) = G := by
  ext d j
  cases j <;> rfl

variable [DecidableEq B]

/-- Old owners avoid both omitted sets. New owners also avoid omitted anchors
and have the identity on omitted tails; the rest of each mark is still free. -/
def liftOwners (P : Type*) (x : U → A ⊕ T → K) (v : B → A ⊕ T → K) :
    U ⊕ B → Expanded A P T B → K :=
  Sum.elim (fun u => join (x u) 0 0) (fun b => join (v b) 0 (Pi.single b 1))

variable [Fintype A] [Fintype T] [Fintype P] [Fintype B]

theorem old_owner (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K) (u : U) :
    F *ᵥ liftOwners P x v (.inl u) = base F *ᵥ x u := by
  funext d
  simp [base,liftOwners,join,mulVec_apply_eq_sum,Fintype.sum_sum_type]

theorem new_owner (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K) (b : B) (d : D) :
    (F *ᵥ liftOwners P x v (.inr b)) d =
      (base F *ᵥ v b) d + F d (.inr (.inr b)) := by
  simp [base,liftOwners,join,mulVec_apply_eq_sum,Fintype.sum_sum_type,
    Pi.single_apply,add_assoc]

/-- Arbitrary simultaneous target images along omitted tail coordinates,
with the actual frame held fixed. -/
theorem prescribe_images (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (hf : Function.Surjective (base F).mulVec)
    (z : B → D → K) :
    ∃ v : B → A ⊕ T → K, ∀ b, F *ᵥ liftOwners P x v (.inr b) = z b := by
  choose v hv using fun b => hf (fun d => z b d - F d (.inr (.inr b)))
  refine ⟨v,fun b => ?_⟩
  funext d
  rw [new_owner,hv,sub_add_cancel]

/-- Independence of actual owner vectors, expressed as surjectivity of
evaluation by ordinary linear forms before and after adjoining the marks. -/
theorem lift_owner_rank (P : Type*) [Fintype P]
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K)
    (h : Function.Surjective (of x).mulVec) :
    Function.Surjective (of (liftOwners P x v)).mulVec := by
  intro y
  obtain ⟨z,hz⟩ := h (fun u => y (.inl u))
  let q (b : B) := y (.inr b) - (of v *ᵥ z) b
  refine ⟨join z 0 q,?_⟩
  funext i
  cases i with
  | inl u =>
    simpa [mulVec_apply_eq_sum,Fintype.sum_sum_type,liftOwners,join] using congrFun hz u
  | inr b =>
    simp [mulVec_apply_eq_sum,Fintype.sum_sum_type,liftOwners,join,Pi.single_apply,q]
    abel

variable [DecidableEq A] [DecidableEq T] [DecidableEq P]

theorem lift_interpolation (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K)
    (h : Interpolates (base F) (anchored x)) :
    Interpolates F (anchored (liftOwners P x v)) := by
  intro y
  let y₀ : A ⊕ U → D → K :=
    Sum.elim (fun a => y (.inl (.inl a))) (fun u => y (.inr (.inl u)))
  obtain ⟨G,s,hs⟩ := h y₀
  let H := joinMatrix G (fun p => y (.inl (.inr p)))
    (fun b d => y (.inr (.inr b)) d - (G *ᵥ v b) d)
  let r : (A ⊕ P) ⊕ (U ⊕ B) → K := join s 0 0
  refine ⟨H,r,?_⟩
  rintro ((a|p)|(u|b)) d
  · simpa [anchored,base,H,joinMatrix,join,r,y₀] using hs (.inl a) d
  · simp [anchored,H,joinMatrix,join,r]
  · simp only [anchored,Sum.elim_inr,old_owner,show base H = G from base_joinMatrix _ _ _]
    exact hs (.inr u) d
  · simp only [anchored,Sum.elim_inr,new_owner,show base H = G from base_joinMatrix _ _ _]
    simp [H,r,join,joinMatrix]

#print axioms prescribe_images
#print axioms lift_owner_rank
#print axioms lift_interpolation
end
end RectangularH3.Projective
