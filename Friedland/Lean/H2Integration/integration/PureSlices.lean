import SquareNew

/-! Common-core heads with no marks. Split the joint matrix by first-axis
label at X_t=e_t. This specialization is only for the local matrix. -/
namespace ResearchVerification.Friedland.SquareH2.PureSlices
open Matrix LiteralParameterGlue
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {a q h : ℕ} {R : Type} [CommRing R]
abbrev Side (h : ℕ) := (Fin 2 × LA h) ⊕ (Fin h × Fin 2)
abbrev Cell (q h : ℕ) := (Fin h × Fin h) ⊕ (Fin q × Side h)
abbrev Test (a q h : ℕ) := Fin q × (Fin a ⊕ LA h ⊕ LA h)
abbrev YZ (a q h : ℕ) := Fin q × Fin a × Bool × LA h

def source (v : YZ a q h → R) : Data R a q h 0 where
  x := Sum.elim (fun p i => if p.2=i then 1 else 0) Fin.elim0
  y := Sum.elim (fun p u => v (p.1,p.2,false,u)) Fin.elim0
  z := Sum.elim (fun p u => v (p.1,p.2,true,u)) Fin.elim0

def idx : Fin a × Cell q h ≃ Fin (nc a h) ⊕ Fin q × Fin (nb a h) where
  toFun
    | (i,.inl p) => .inl (crCode (i,p))
    | (i,.inr (b,p)) => .inr (b,brCode (i,p))
  invFun
    | .inl j => ((crCode.symm j).1,.inl (crCode.symm j).2)
    | .inr (b,j) => ((brCode.symm j).1,.inr (b,(brCode.symm j).2))
  left_inv := by rintro ⟨i,p|⟨b,p⟩⟩ <;> simp
  right_inv := by rintro (j|⟨b,j⟩) <;> simp

def pair : Cell q h → Axis q h × Axis q h
  | .inl (u,w) => (.inr u,.inr w)
  | .inr (b,.inl (u,w)) => (.inl (b,u),axisAt b w)
  | .inr (b,.inr (u,w)) => (.inr u,.inl (b,w))

theorem pair_inj : Function.Injective (pair (q:=q) (h:=h)) := by
  rintro (⟨u,w⟩|⟨b,⟨j,k|k⟩|⟨j,k⟩⟩) (⟨v,z⟩|⟨c,⟨l,m|m⟩|⟨l,m⟩⟩) <;>
    simp [pair,axisAt] <;> grind

def testEq (i : Fin a) : Fin a ⊕ LA h ⊕ LA h → LE a h 0
  | .inl t => .inl (t,.inl i)
  | .inr u => .inl (i,.inr u)

def pick (i : Fin a) (r : Test a q h) : Fin (ns a h 0) ⊕ Fin q × Fin (nl a h 0) :=
  .inr (r.1,leCode (testEq i r.2))

theorem read_entry (D : Data R a q h 0) (i j : Fin a) (r : Test a q h) (p : Cell q h) :
    jointMatrix D (pick i r) (idx (j,p)) =
    entry D (j,pair p) (localEq r.1 (testEq i r.2)) := by
  rcases r with ⟨b,u⟩
  rcases p with ⟨m,n⟩|⟨c,w⟩
  · change localMatrix D b (leCode (testEq i u)) (finSumFinEquiv (.inr (crCode (j,m,n)))) = _
    unfold localMatrix
    rw [localAt_core]
    simp [coreAt,pair]
  · by_cases hb : b=c
    · subst c
      change (if b=b then localMatrix D b (leCode (testEq i u)) (finSumFinEquiv (.inl (brCode (j,w)))) else 0) = _
      rw [if_pos rfl]
      unfold localMatrix
      rw [localAt_border]
      rcases w with ⟨m,n⟩|⟨m,n⟩ <;> simp [borderAt,localPartition,pair,axisAt]
    · simp only [jointMatrix,HeadCoreJointLift.joint,pick,idx]
      rcases w with ⟨m,n|n⟩|⟨m,n⟩ <;>
        rcases u with t|((t|t)|(t|t)) <;>
          simp [testEq,localEq,pair,axisAt,entry,Y,Z,hb]

theorem off (v : YZ a q h → R) (i j : Fin a) (r : Test a q h) (p : Cell q h)
    (hne : i≠j) : jointMatrix (source v) (pick i r) (idx (j,p))=0 := by
  rw [read_entry]
  rcases r with ⟨b,t|t|t⟩ <;> simp [testEq,localEq,entry,X,source,hne]

def slice (v : YZ a q h → R) (i : Fin a) : Matrix (Test a q h) (Cell q h) R :=
  (jointMatrix (source v)).submatrix (pick i) (fun p => idx (i,p))

theorem split_injective (v : YZ a q h → ℂ)
    (hv : ∀ i, Function.Injective (slice v i).mulVec) :
    Function.Injective (jointMatrix (source v)).mulVec := by
  have eq (f : Fin (nc a h) ⊕ Fin q × Fin (nb a h) → ℂ) (i : Fin a) (r : Test a q h) :
      (jointMatrix (source v)).mulVec f (pick i r) =
      (slice v i).mulVec (fun p => f (idx (i,p))) r := by
    simp only [Matrix.mulVec,dotProduct]
    rw [← Equiv.sum_comp idx,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      exact Finset.sum_eq_zero fun p _ => by rw [off _ _ _ _ _ (Ne.symm hj),zero_mul]
    · simp
  intro f g e
  funext x
  obtain ⟨⟨i,p⟩,rfl⟩ := idx.surjective x
  exact congrFun (hv i (show (slice v i).mulVec (fun p => f (idx (i,p))) =
    (slice v i).mulVec (fun p => g (idx (i,p))) from by
      funext r; rw [← eq,← eq,e])) p

theorem common_slices (hh : ∀ i : Fin a, ∃ v : YZ a q h → ℂ,
    Function.Injective (slice v i).mulVec) :
    ∃ D : Data ℂ a q h 0, Function.Injective (jointMatrix D).mulVec := by
  let Xs := (MvPolynomial.X : YZ a q h → MvPolynomial (YZ a q h) ℂ)
  have ev (i : Fin a) (v : YZ a q h → ℂ) :
      (slice Xs i).map (MvPolynomial.eval v)=slice v i := by
    have H : mapData (MvPolynomial.eval v) (source Xs)=source v := by
      unfold mapData source
      congr 1
      all_goals funext t j; rcases t with t|t
      all_goals first | exact Fin.elim0 t | simp [Xs,apply_ite]
    ext r p
    exact congrArg (fun M => M (pick i r) (idx (i,p)))
      ((mapJoint (MvPolynomial.eval v) (source Xs)).trans (congrArg jointMatrix H))
  obtain ⟨v,hv⟩ := FieldPolynomialTransfer.common_injective
    (fun _ : Fin a => Test a q h) (fun _ => Cell q h) (slice Xs) (by
      intro i
      obtain ⟨v,hv⟩ := hh i
      exact ⟨v,by rw [ev];exact hv⟩)
  exact ⟨source v,split_injective v (fun i => by rw [← ev]; exact hv i)⟩
#print axioms common_slices
end
end ResearchVerification.Friedland.SquareH2.PureSlices
