import OuterNearPhysicalRows
import OuterNearCollisionMinor

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W : Type*} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {a b c r m n : ℕ}

/-- The selected sites are indices of the same physical donor label array. -/
structure CollisionSites (I W : Type*) (m : ℕ) where
  evaluation : I → Fin m
  privateLabel : W → I → Fin m
  anchor : W → Fin m

def collisionAxis (j : CollisionIndex I W) : CollisionIndex I W → ℂ :=
  fun k => if j=k then 1 else 0

def collisionWeight (S : CollisionSites I W m) (w : W) (j : Fin m) : ℂ :=
  (∑ i, if j=S.privateLabel w i then 1 else 0) -
    (if j=S.anchor w then (Fintype.card I : ℂ) else 0)

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem collision_weight_sum {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : CollisionSites I W m) (w : W) (F : Fin m → E) :
    (∑ j, collisionWeight S w j • F j) =
      (∑ i, F (S.privateLabel w i)) - (Fintype.card I : ℂ) • F (S.anchor w) := by
  simp only [collisionWeight,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul,
    ite_smul,one_smul,zero_smul]
  rw [Finset.sum_comm]
  simp

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
def collisionPhysical (S : CollisionSites I W m) (y : ListOf r b)
    (src : Fin m → Fin r) (s : Fin r → ℂ) (v : Fin m → ℂ)
    (q : CollisionIndex I W) : Coords b :=
  match q with
  | .inl i => y (src (S.evaluation i))
  | .inr (w,i) =>
    ∑ j, (collisionWeight S w j *
      ((v j-v (S.evaluation i))/(s (src j)-s (src (S.evaluation i))))) • y (src j)

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
/-- Before making any coordinate projection, these are actual rows on
the +3 receiver in the single raw tangent family. -/
theorem collision_physical_mem (ha : 0<a) (h : Fin a)
    (S : CollisionSites I W m) (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (V : ListOf r a) (src : Fin m → Fin r)
    (fullOwner : Fin n → Fin r) (v : Fin m → ℂ) (u : W → Fin n → ℂ)
    (hx : ∀ j, x (src j)=axis h)
    (hf : ∀ j, f (src j)=axis (nearNext ha h 1))
    (hfull : ∀ j, x (fullOwner j)=axis (nearNext ha h 1))
    (hs : Function.Injective (s ∘ src))
    (hV : ∀ j, V (src j)=v j • axis (nearNext ha h 3))
    (hcancel : ∀ w, (∑ j, collisionWeight S w j • y (src j))+
      (∑ j, u w j • y (fullOwner j))=0)
    (q : CollisionIndex I W) :
    box (axis (nearNext ha h 3)) (collisionPhysical S y src s v q)
      (z (src (Sum.elim S.evaluation (fun q => S.evaluation q.2) q))) ∈
        transfer x y z f s V := by
  rcases q with i|⟨w,i⟩
  · exact constant_mem fun _ _ => base_le_radial _ _ _ _
      (first_mem x y z (src (S.evaluation i)) (axis (nearNext ha h 3)))
  · exact near_four_owner_partial_row ha h x f y z s V src fullOwner
      v (collisionWeight S w) (u w) hx hf hfull hs hV (hcancel w) (S.evaluation i)

omit [Fintype W] in
def collisionReadback (S : CollisionSites I W m) (y : ListOf r b)
    (src : Fin m → Fin r) (s : Fin r → ℂ) (v : Fin m → ℂ)
    (Q : Coords b →ₗ[ℂ] (CollisionIndex I W → ℂ)) :
    Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ :=
  Matrix.of fun i j => Q (collisionPhysical S y src s v i) j

omit [Fintype W] in
/-- Read the selected collision minor from the actual corrected rows.
The hypotheses are exact statements about projections of the same raw y
and the same raw slope/velocity lists; no rank of a surrogate is assumed. -/
theorem collision_readback_eq (S : CollisionSites I W m) (y : ListOf r b)
    (src : Fin m → Fin r) (s : Fin r → ℂ) (v : Fin m → ℂ)
    (Q : Coords b →ₗ[ℂ] (CollisionIndex I W → ℂ))
    (t : I → ℂ) (c : W → ℂ) (ε : ℂ)
    (hE : ∀ i, Q (y (src (S.evaluation i)))=collisionAxis (.inl i))
    (hP : ∀ w i, Q (y (src (S.privateLabel w i)))=collisionAxis (.inr (w,i)))
    (hA : ∀ w, Q (y (src (S.anchor w)))=0)
    (hse : ∀ i, s (src (S.evaluation i))=t i)
    (hsp : ∀ w i, s (src (S.privateLabel w i))=t i+c w*ε)
    (hve : ∀ i, v (S.evaluation i)=0)
    (hvp : ∀ w i, v (S.privateLabel w i)=1) :
    collisionReadback S y src s v Q = collisionMinor t c ε := by
  classical
  have hp (w : W) (i : I) :
      Q (collisionPhysical S y src s v (.inr (w,i))) =
        ∑ l, (t l+c w*ε-t i)⁻¹ • collisionAxis (.inr (w,l)) := by
    unfold collisionPhysical
    simp only [mul_smul]
    rw [collision_weight_sum]
    simp only [map_sub,map_sum,map_smul,hA,smul_zero,sub_zero,hse,hsp,hve,hvp,
      hP,one_div]
  ext row col
  rcases row with i|⟨w,i⟩ <;> rcases col with j|⟨z,j⟩
  · simp only [collisionReadback,Matrix.of_apply,collisionPhysical,hE,collisionAxis,
      Sum.inl.injEq,collisionMinor]
  · simp [collisionReadback,collisionPhysical,hE,collisionAxis,collisionMinor]
  · simp [collisionReadback,hp,collisionAxis,collisionMinor,Finset.sum_apply]
  · simp only [collisionReadback,Matrix.of_apply,hp,collisionMinor,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,collisionAxis,Sum.inr.injEq,Prod.mk.injEq]
    by_cases hw : w=z
    · subst z
      simp
    · simp [hw]

/-- The genuine selected response has no left relation once its matched
collision minor is nonzero. This is not yet all receiver rows. -/
theorem collision_readback_no_left
    (M : Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ)
    (t : I → ℂ) (c : W → ℂ) (ε : ℂ)
    (hM : M=collisionMinor t c ε) (hd : (collisionMinor t c ε).det≠0) :
    ∀ w, Matrix.vecMul w M=0 → w=0 := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (by rwa [hM]))
  intro w hw
  apply Matrix.vecMul_injective_iff_isUnit.2 hU
  simpa only [Matrix.zero_vecMul] using hw

#print axioms collision_physical_mem
#print axioms collision_readback_eq
#print axioms collision_readback_no_left
end
end RectangularH3.PaperOuter44.Receiver
