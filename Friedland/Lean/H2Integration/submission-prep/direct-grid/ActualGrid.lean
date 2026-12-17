import CoreGeometry
import DirectModularGrid
import CrossIndex

/-! Exact residue-coordinate transfer, using the existing local/cross
conormal decomposition. No generic-point selection is required once
all actual block kernels have been certified. -/
namespace ResearchVerification.Friedland.SquareH2.LiteralParameterGlue
open Matrix GroupedCollisionGlue
open scoped Nat BigOperators
variable {a q h k : ℕ}

theorem fixed_spans (D : Data ℂ a q h k)
    (Hloc : Function.Injective (jointMatrix D).mulVec)
    (Hcross : ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix D b c).mulVec) :
    ∀ T : Fin a → Axis q h → Axis q h → ℂ,
      ∃ u : Point q a k → Fin a → ℂ, ∃ v w : Point q a k → Axis q h → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(Y D t j*Z D t k) +
          X D t i*(v t j*Z D t k) + X D t i*(Y D t j*w t k)) := by
  classical
  refine GroupedCollisionGlue.spans_of_conormal_zero (X D) (Y D) (Z D) ?_
  refine HeadCoreSupport.conormal_zero axisBlock pointOwner (X D) (Y D) (Z D)
    (supportedY D) (supportedZ D) ?_ ?_
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := joint_zero D Hloc (fun j => f (coreAt j))
      (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have hz := cross_from_test D b c f H hsupport
    have h0 : (fun j => f (crossAt b c j))=0 :=
      Hcross b c hbc (hz.trans (Matrix.mulVec_zero _).symm)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj

def residueData (E : Data (ZMod 1009) a q h k) : Data ℤ a q h k :=
  ⟨fun t i => (E.x t i).val,fun t j => (E.y t j).val,fun t j => (E.z t j).val⟩

theorem residue_mod (E : Data (ZMod 1009) a q h k) :
    mapData (Int.castRingHom (ZMod 1009)) (residueData E) = E := by
  cases E
  simp [mapData,residueData,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem residue_Y (E : Data (ZMod 1009) a q h k) (t : Point q a k) (j : Axis q h) :
    Y (residueData E) t j = ((Y E t j).val : ℤ) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Y,residueData,H]
  · rfl
  · simp [Y]
  · rfl

theorem residue_Z (E : Data (ZMod 1009) a q h k) (t : Point q a k) (j : Axis q h) :
    Z (residueData E) t j = ((Z E t j).val : ℤ) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Z,residueData,H]
  · rfl
  · simp [Z]
  · rfl

/-- Each cross block may use its own prime; all are evaluated at the same
integer point configuration, obtained by taking canonical residues. -/
theorem bounded_of_residue (a m q h k : ℕ)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (hd : 1009 ≤ 2*(a*m*m)+1) (E : Data (ZMod 1009) a q h k)
    (hj : ∀ v, (jointMatrix E).mulVec v=0 → v=0)
    (hc : ∀ b c : Fin q, b≠c → ∃ p : ℕ, p.Prime ∧
      ∀ v : Fin (nx a) → ZMod p,
        (crossMatrix (mapData (Int.castRingHom (ZMod p)) (residueData E)) b c).mulVec v=0 → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  classical
  letI : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
  let D := residueData E
  let G := mapData (Int.castRingHom ℂ) D
  have hJ : Function.Injective (jointMatrix G).mulVec := by
    intro v w he
    have hv : (jointMatrix G).mulVec (v-w)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
    rw [show jointMatrix G = (jointMatrix D).map (Int.castRingHom ℂ) from (mapJoint _ D).symm] at hv
    apply sub_eq_zero.mp
    apply ResearchVerification.Friedland.Submission.DirectGrid.complex_kernel 1009 (jointMatrix D) _ _ hv
    intro f hf
    rw [mapJoint,show mapData (Int.castRingHom (ZMod 1009)) D=E from residue_mod E] at hf
    exact hj f hf
  have hC (b c : Fin q) (hbc : b≠c) : Function.Injective (crossMatrix G b c).mulVec := by
    obtain ⟨p,hp,hp'⟩ := hc b c hbc
    letI : Fact p.Prime := ⟨hp⟩
    intro v w he
    have hv : (crossMatrix G b c).mulVec (v-w)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
    rw [show crossMatrix G b c = (crossMatrix D b c).map (Int.castRingHom ℂ) from (mapCross _ D b c).symm] at hv
    apply sub_eq_zero.mp
    apply ResearchVerification.Friedland.Submission.DirectGrid.complex_kernel p (crossMatrix D b c) _ _ hv
    intro f hf
    rw [mapCross] at hf
    exact hp' f hf
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  let x (t : Fin (SquareWidthAnchors.expected a m)) (i : Fin a) : Fin (2*(a*m*m)+1) :=
    ⟨(X E (er.symm t) i).val,(ZMod.val_lt _).trans_le hd⟩
  let y (t : Fin (SquareWidthAnchors.expected a m)) (j : Fin m) : Fin (2*(a*m*m)+1) :=
    ⟨(Y E (er.symm t) (eb.symm j)).val,(ZMod.val_lt _).trans_le hd⟩
  let z (t : Fin (SquareWidthAnchors.expected a m)) (j : Fin m) : Fin (2*(a*m*m)+1) :=
    ⟨(Z E (er.symm t) (eb.symm j)).val,(ZMod.val_lt _).trans_le hd⟩
  have hx (t : Fin (SquareWidthAnchors.expected a m)) (i : Fin a) :
      ((x t i).val : ℂ)=X G (er.symm t) i := by
    simp [x,G,D,X,mapData,residueData]
  have hy (t : Fin (SquareWidthAnchors.expected a m)) (j : Fin m) :
      ((y t j).val : ℂ)=Y G (er.symm t) (eb.symm j) := by
    rw [show G=mapData (Int.castRingHom ℂ) D from rfl,mapY,show D=residueData E from rfl,residue_Y]
    simp [y]
  have hz (t : Fin (SquareWidthAnchors.expected a m)) (j : Fin m) :
      ((z t j).val : ℂ)=Z G (er.symm t) (eb.symm j) := by
    rw [show G=mapData (Int.castRingHom ℂ) D from rfl,mapZ,show D=residueData E from rfl,residue_Z]
    simp [z]
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨u,v,w,H⟩ := fixed_spans G hJ hC (fun i j k => T i (eb j) (eb k))
  refine ⟨fun t i => u (er.symm t) i,fun t j => v (er.symm t) (eb.symm j),
    fun t k => w (er.symm t) (eb.symm k),?_⟩
  intro i j k
  simp only [hx,hy,hz]
  have hh := H i (eb.symm j) (eb.symm k)
  simp only [Equiv.apply_symm_apply] at hh
  exact hh.trans ((er.symm).sum_comp (fun t =>
    u t i*(Y G t (eb.symm j)*Z G t (eb.symm k))+
    X G t i*(v t (eb.symm j)*Z G t (eb.symm k))+
    X G t i*(Y G t (eb.symm j)*w t (eb.symm k)))).symm

open ResearchVerification.Friedland.Submission.CrossCommutator

def headX {K : Type*} [CommRing K] (D : Data K a q h k) (b : Fin q) :
    Matrix (Fin a) (Fin a) K := fun t i => D.x (.inl (b,t)) i

def headY {K : Type*} [CommRing K] (D : Data K a q h k) (b : Fin q) :
    Fin a → Fin 2 → K := fun t u => D.y (.inl (b,t)) (.inl u)

def headZ {K : Type*} [CommRing K] (D : Data K a q h k) (b : Fin q) :
    Fin a → Fin 2 → K := fun t u => D.z (.inl (b,t)) (.inl u)

theorem cross_indexed_matches {K : Type*} [Field K] (D : Data K a q h k)
    (b c : Fin q) (e : XE a) (p : XR a) :
    crossMatrix D b c (xeCode e) (xrCode p) =
      crossIndexed (headX D b) (headX D c) (headY D b) (headZ D c) e p := by
  rcases e with ⟨t,j|j⟩ <;> rcases p with ⟨i,u,v⟩ <;>
    simp [crossMatrix,crossAt,crossEq,entry,X,Y,Z,crossIndexed,headX,headY,headZ]

theorem indexed_to_original {K : Type*} [Field K] (D : Data K a q h k)
    (b c : Fin q)
    (H : ∀ f : XR a → K,
      (crossIndexed (headX D b) (headX D c) (headY D b) (headZ D c)).mulVec f=0 → f=0)
    (v : Fin (nx a) → K) (hv : (crossMatrix D b c).mulVec v=0) : v=0 := by
  let f : XR a → K := fun p => v (xrCode p)
  have hf : (crossIndexed (headX D b) (headX D c) (headY D b) (headZ D c)).mulVec f=0 := by
    funext e
    have hh := congrFun hv (xeCode e)
    change (∑ j : Fin (nx a), crossMatrix D b c (xeCode e) j*v j)=0 at hh
    rw [← xrCode.sum_comp (fun j => crossMatrix D b c (xeCode e) j*v j)] at hh
    simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,f,cross_indexed_matches] using hh
  have h0 := H f hf
  funext j
  simpa [f] using congrFun h0 (xrCode.symm j)


end ResearchVerification.Friedland.SquareH2.LiteralParameterGlue
