import ResearchVerification.Friedland.RectH2.AdjacentCross
import ResearchVerification.Friedland.RectH2.LoewnerNormal

/-! Faithful port of c8501590fc9141b0284fc1a4922fe5e88107041e,
common-column-amplification/PROOF.md §1.
The second and private third coordinates are supported in the
same owner block. The third axis also has the common space S.
At a common tuple the diagonal conormals vanish first, then the
cross conormals vanish, with the shared term already zero.
The nonempty common polynomial open is a separate obligation. -/
namespace ResearchVerification.Friedland.RectH2.SharedColumnGluing

open scoped BigOperators
open Matrix PartialTangent AdjacentCross

section Support
variable {G : Type} [DecidableEq G] {B : G → Type} {S : Type}

/-- Zero extension of a dependent coordinate block. -/
def fiber (g : G) (v : B g → ℂ) (j : Sigma B) : ℂ :=
  if h : j.1=g then v (cast (congrArg B h) j.2) else 0

theorem fiber_same (g : G) (v : B g → ℂ) (j : B g) :
    fiber g v ⟨g,j⟩=v j := by
  simp [fiber]

theorem fiber_other (g h : G) (v : B g → ℂ) (j : B h) (hne : h≠g) :
    fiber g v ⟨h,j⟩=0 := by
  simp [fiber,hne]

def shared (g : G) (v : B g ⊕ S → ℂ) : Sigma B ⊕ S → ℂ
  | .inl j => fiber g (fun k => v (.inl k)) j
  | .inr s => v (.inr s)

variable [Fintype G] [∀ g, Fintype (B g)]

theorem sum_fiber_mul (g : G) (v : B g → ℂ) (f : Sigma B → ℂ) :
    (∑ j : Sigma B, fiber g v j*f j)=∑ j : B g,v j*f ⟨g,j⟩ := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp only [fiber_same]
  · intro h _ hne
    simp [fiber_other g h v _ hne]
  · simp

theorem sum_shared_mul [Fintype S] (g : G) (v : B g ⊕ S → ℂ)
    (f : Sigma B ⊕ S → ℂ) :
    (∑ k : Sigma B ⊕ S,shared g v k*f k)=
      ∑ k : B g ⊕ S,v k*f (k.elim (fun j => .inl ⟨g,j⟩) Sum.inr) := by
  simp only [Fintype.sum_sum_type,shared,sum_fiber_mul,Sum.elim_inl,Sum.elim_inr]

end Support

section CrossAction
variable {I J K R S : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]

theorem cross_left_action (x : R → I → ℂ) (y : R → J → ℂ)
    (x' : S → I → ℂ) (z : S → K → ℂ) (F : I × J × K → ℂ)
    (t : R) (k : K) :
    (crossMatrix x y x' z).transpose.mulVec F (.inl (t,k)) =
      LoewnerNormal.third x y F t k := by
  classical
  change (∑ q : I × J × K,crossMatrix x y x' z q (.inl (t,k))*F q)=_
  simp only [Fintype.sum_prod_type,LoewnerNormal.third]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp [crossMatrix]
  · intro k' _ hne
    simp [crossMatrix,Ne.symm hne]
  · simp

theorem cross_right_action (x : R → I → ℂ) (y : R → J → ℂ)
    (x' : S → I → ℂ) (z : S → K → ℂ) (F : I × J × K → ℂ)
    (t : S) (j : J) :
    (crossMatrix x y x' z).transpose.mulVec F (.inr (t,j)) =
      LoewnerNormal.second x' z F t j := by
  classical
  change (∑ q : I × J × K,crossMatrix x y x' z q (.inr (t,j))*F q)=_
  simp only [Fintype.sum_prod_type,LoewnerNormal.second]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [crossMatrix]
  · intro j' _ hne
    simp [crossMatrix,Ne.symm hne]
  · simp

end CrossAction

section Gluing
variable {G I S : Type} {B C R : G → Type}
  [Fintype G] [DecidableEq G] [Fintype I] [Fintype S]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]

/-- The paper's actual conormal gluing, for arbitrary finite block
families and arbitrary shared space, with one common local tuple.
No dimension-count or disjointness assumption about tangent images
is added. -/
theorem glue_at
    (x : ∀ g, R g → I → ℂ) (y : ∀ g, R g → B g → ℂ)
    (z : ∀ g, R g → C g ⊕ S → ℂ)
    (hd : ∀ g, At (fun _ : R g => true) (x g) (y g) (z g))
    (hc : ∀ g h, g≠h → Function.Surjective
      (crossMatrix (x g) (y g) (x h) (fun t k => z h t (.inl k))).mulVec) :
    ActualSpan I (Sigma B) (Sigma C ⊕ S) (Sigma R) := by
  classical
  let X : Sigma R → I → ℂ := fun t i => x t.1 t.2 i
  let Y : Sigma R → Sigma B → ℂ := fun t => fiber t.1 (y t.1 t.2)
  let Z : Sigma R → Sigma C ⊕ S → ℂ := fun t => shared t.1 (z t.1 t.2)
  let M := matrix (fun _ : Sigma R => true) X Y Z
  have hinj : Function.Injective M.transpose.mulVec := by
    apply FiniteDeformation.injective_of_zero
    intro F hF
    obtain ⟨hf,hs,ht⟩ :=
      (LoewnerNormal.conormal_iff (fun _ : Sigma R => true) X Y Z F).mp hF
    let Fd (g : G) : I × B g × (C g ⊕ S) → ℂ :=
      fun q => F (q.1,⟨g,q.2.1⟩,
        q.2.2.elim (fun k => .inl ⟨g,k⟩) Sum.inr)
    have hD (g : G) : Fd g=0 := by
      let D := matrix (fun _ : R g => true) (x g) (y g) (z g)
      have hsur := (at_iff_surjective (fun _ : R g => true) (x g) (y g) (z g)).mp (hd g)
      have hzero : D.transpose.mulVec (Fd g)=0 := by
        apply (LoewnerNormal.conormal_iff (fun _ : R g => true)
          (x g) (y g) (z g) (Fd g)).mpr
        refine ⟨?_,?_,?_⟩
        · intro t _ i
          have H := hf ⟨g,t⟩ rfl i
          change (∑ j : Sigma B, ∑ k : Sigma C ⊕ S,
            (fiber g (y g t) j*shared g (z g t) k)*F (i,j,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul,sum_fiber_mul] at H
          simpa only [LoewnerNormal.first,Fd,mul_assoc,← Finset.mul_sum] using H
        · intro t _ j
          have H := hs ⟨g,t⟩ rfl ⟨g,j⟩
          change (∑ i : I, ∑ k : Sigma C ⊕ S,
            (x g t i*shared g (z g t) k)*F (i,⟨g,j⟩,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul] at H
          simpa only [LoewnerNormal.second,Fd,mul_assoc,← Finset.mul_sum] using H
        · intro t k
          let K₀ : Sigma C ⊕ S :=
            k.elim (fun k' => .inl ⟨g,k'⟩) Sum.inr
          have H := ht ⟨g,t⟩ K₀
          change (∑ i : I, ∑ j : Sigma B,
            (x g t i*fiber g (y g t) j)*F (i,j,K₀))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_fiber_mul] at H
          simpa only [LoewnerNormal.third,Fd,K₀,mul_assoc,← Finset.mul_sum] using H
      have hi : Function.Injective D.transpose.mulVec :=
        FiniteDeformation.injective_of_transpose_surjective D.transpose
          (by simpa only [Matrix.transpose_transpose] using hsur)
      exact hi (hzero.trans (Matrix.mulVec_zero _).symm)
    let Fc (g h : G) : I × B g × C h → ℂ :=
      fun q => F (q.1,⟨g,q.2.1⟩,.inl ⟨h,q.2.2⟩)
    have hC (g h : G) (hne : g≠h) : Fc g h=0 := by
      let N := crossMatrix (x g) (y g) (x h) (fun t k => z h t (.inl k))
      have hzero : N.transpose.mulVec (Fc g h)=0 := by
        funext c
        rcases c with ⟨t,k⟩|⟨t,j⟩
        · change N.transpose.mulVec (Fc g h) (.inl (t,k))=0
          rw [show N = _ from rfl,cross_left_action]
          have H := ht ⟨g,t⟩ (.inl ⟨h,k⟩)
          change (∑ i : I, ∑ j : Sigma B,
            (x g t i*fiber g (y g t) j)*F (i,j,.inl ⟨h,k⟩))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_fiber_mul] at H
          simpa only [LoewnerNormal.third,Fc,mul_assoc,← Finset.mul_sum] using H
        · change N.transpose.mulVec (Fc g h) (.inr (t,j))=0
          rw [show N = _ from rfl,cross_right_action]
          have H := hs ⟨h,t⟩ rfl ⟨g,j⟩
          change (∑ i : I, ∑ k : Sigma C ⊕ S,
            (x h t i*shared h (z h t) k)*F (i,⟨g,j⟩,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul] at H
          have hz (i : I) (s : S) : F (i,⟨g,j⟩,.inr s)=0 :=
            congrFun (hD g) (i,j,.inr s)
          simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hz,
            mul_zero,Finset.sum_const_zero,add_zero] at H
          simpa only [LoewnerNormal.second,Fc,mul_assoc,← Finset.mul_sum] using H
      have hi : Function.Injective N.transpose.mulVec :=
        FiniteDeformation.injective_of_transpose_surjective N.transpose
          (by simpa only [Matrix.transpose_transpose] using hc g h hne)
      exact hi (hzero.trans (Matrix.mulVec_zero _).symm)
    funext q
    rcases q with ⟨i,⟨g,j⟩,k⟩
    rcases k with ⟨h,k⟩|s
    · by_cases he : g=h
      · subst h
        exact congrFun (hD g) (i,j,.inl k)
      · exact congrFun (hC g h he) (i,j,k)
    · exact congrFun (hD g) (i,j,.inr s)
  have hsur : Function.Surjective M.mulVec := by
    simpa only [Matrix.transpose_transpose] using
      FiniteDeformation.transpose_surjective _ hinj
  have hspan := (at_iff_surjective (fun _ : Sigma R => true) X Y Z).mpr hsur
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,h⟩ := hspan T
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [if_true] using h i j k

end Gluing

#print axioms sum_fiber_mul
#print axioms sum_shared_mul
#print axioms cross_left_action
#print axioms cross_right_action
#print axioms glue_at
end ResearchVerification.Friedland.RectH2.SharedColumnGluing
