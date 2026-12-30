import FA1335LocalPhysicalData2039
import FA1335PhysicalCodeSound2039
import FAV24PhysicalRecipe2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S RectangularH3 Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
noncomputable section

def actualL := packetLeadRow2039 owner next l u group alpha beta Aexp Bexp v
def actualT (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (PhysicalColumns2039 a b c r Pair (Fin ntr)) ℂ :=
  physicalMatrix2039 owner next l u Y Z actualL source basis src q0 qs

def sourceRows (p : Fin ntr) (Y : Fin r → Fin b → ℂ) :
    Matrix (Fin (pm p)) (Fin b) ℂ := fun i=>Y (mark p i)
def nextRows (p : Fin ntr) (Y : Fin r → Fin b → ℂ) :
    Matrix (Fin (ps p)) (Fin b) ℂ := fun i=>Y (markNext p i)

def physMask (p : Fin ntr) (j : Fin (pm p)) : Bool := inSourceMask p (mark p j)

def trueRecipe (p : Fin ntr) : SlotRecipe2039 (pm p) (pk p) (pd p) :=
  transferRecipe2039 (localEquiv p) (localSel p) (kind p) (physMask p)

theorem markInjective (p : Fin ntr) : Function.Injective (mark p) := by
  intro i j h
  have h' := FAHall2039.FAFullPacket1335.ownerLabel.injective h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

theorem mask_singleton (p : Fin ntr) (j : Fin (pm p)) (h : kind p=false) :
    physMask p j=decide (j=localEquiv p (.inr (localSel p))) := by
  unfold physMask inSourceMask
  simp only [h,Bool.false_eq_true,if_false]
  rw [←actualSelLabel p]
  by_cases eq : j=localEquiv p (.inr (localSel p))
  · simp [eq]
  · have ne : mark p j≠mark p (localEquiv p (.inr (localSel p))) :=
      fun h=>eq (markInjective p h)
    simp [eq,ne]

/-- Exact literal physical cofactor coefficient isolation of all 258
transfer columns, with chosen owner label indexed by the actual local
physical pair embedding. -/
theorem actualLeadSelect_eq (p : Fin ntr) (q : Pair)
    (h : cofactorIndexSupport2039 src q0 qs q p) (i : Fin a) :
    actualL i q p =
      if i=dest p then physicalLeadSelect2039 (localPair p) (localEquiv p) (localSel p)
        (kind p) (physMask p) (sgn p : ℂ) q else 0 := by
  unfold actualL
  rw [actualCode p q h i]
  obtain ⟨j,rfl⟩ := localSupport p q h
  change (expectedCode p (mark p j) i : ℂ)=_
  unfold physicalLeadSelect2039
  rw [(localPair p).injective.extend_apply]
  by_cases hi : i=dest p
  · rw [if_pos hi]
    unfold expectedCode
    cases hk : kind p
    · simp only [Bool.false_eq_true,if_false]
      rw [←mask_singleton p j hk]
      change ((if i=dest p ∧ physMask p j=true then sgn p else 0 : ℤ) : ℂ)=_
      simp [hi]
    · simp only [if_true]
      change ((if i=dest p ∧ physMask p j=true then sgn p else 0 : ℤ) : ℂ)=_
      simp [hi]
  · simp [expectedCode,hi]

/-- All true next-owner and source-owner factors belong to the SAME
physical Y specialization. Its actual quotient gives the local recipe row
as an actual physical box in the global matrix. No remaining supply axiom. -/
theorem actualTransferBox (p : Fin ntr) (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (F : Matrix (Fin b) (Fin (pk p)) ℂ)
    (quot : Packet.QuotientSplit (nextRows p Y) F)
    (Ur : Function.Surjective (nextRows p Y).mulVec)
    (spark : Packet.Spark (sourceRows p Y*F)) :
    Packet.box (Packet.axis (dest p))
      (Matrix.vecMul ((trueRecipe p).row (sourceRows p Y*F)) (sourceRows p Y))
      (Z (evalMark p)) ∈ (actualT Y Z).mulVecLin.range := by
  classical
  have kills (i : Fin b) (h : src p i=false) : Matrix.vecMul (Y (basis p i)) F=0 := by
    obtain ⟨j,hj⟩ := srcBasisInr p i h
    have eq : basis p i=markNext p j := by rw [actualBasisLabel p i,hj]; rfl
    rw [eq]
    exact congrFun quot.killed j
  have Munit : IsUnit (packetBasis2039 Y (basis p)) := by
    have hu := packetComplementUnit2039 (sourceRows p Y) (nextRows p Y) F quot Ur spark
      (localEquiv p) (basisEquiv p)
    have eq : packetBasis2039 Y (basis p)=Matrix.of (fun i j=>Sum.elim
        (fun t=>sourceRows p Y (localEquiv p (.inl t)) j)
        (fun t=>nextRows p Y t j) (basisEquiv p i)) := by
      ext i j
      change Y (basis p i) j=_
      rw [actualBasisLabel p i]
      have eval (x : Fin (pk p)⊕Fin (ps p)) :
          Y (Sum.elim (fun t=>mark p (localEquiv p (.inl t))) (markNext p) x) j =
            Sum.elim (fun t=>sourceRows p Y (localEquiv p (.inl t)) j)
              (fun t=>nextRows p Y t j) x := by
        cases x <;> rfl
      exact eval (basisEquiv p i)
    rw [eq]
    exact hu
  have nonzero : (sgn p : ℂ)≠0 := by exact_mod_cast sgnNonzero p
  exact physical_transfer_recipe2039 owner next l u Y Z actualL source basis src q0 qs
    l_q0 l_qs p (dest p) (evalMark p) (localPair p) (mark p) (fun _=>rfl)
    F kills spark (localEquiv p) (localSel p) (localSelPair p) (localSupport p)
    (localComplementDisjoint p) Munit (kind p) (physMask p) (sgn p : ℂ) nonzero
    (actualEval p) (fun i q h=>actualLeadSelect_eq p q h i)

#print axioms actualLeadSelect_eq
#print axioms actualTransferBox
end
end RectangularH3.FAActual13352039
