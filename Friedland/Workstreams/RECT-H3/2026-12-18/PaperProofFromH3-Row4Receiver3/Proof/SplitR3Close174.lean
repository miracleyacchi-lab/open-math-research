import SplitReceiverReady174
import SixOneCommonSurj140
import SplitR3JointRank174
import SplitR3BankPhysical174
import SplitR3DonorFrames174
import SplitR3UnitBind174
import SplitR3ThirdPhysical174

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
noncomputable section

def r3MixedSource (D : R3Frame) (E0 : R3E0) (E1 : R3E1) (x : Params → ℂ) :
    R3Seat → Fin 26 → Coords 66 :=
  Sum.elim (fun i j => midRaw x (r3Block.labels i j))
    (fun i => r3PhysicalMid E0 E1 (r3Frames D) x (r3NestedSlots i))

theorem r3_source_origin (D : R3Frame) (E0 : R3E0) (E1 : R3E1)
    (h0 : R3Free0 E0) (h1 : R3Free1 E1) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r3Frames D) x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc (r3Frames D) x (next i)).submatrix j id).det≠0)
    (s : R3Seat) (j : Fin 26) :
    box (axis (3 : Fin 15)) (r3MixedSource D E0 E1 x s j) (commonThirdRaw q (r3JointLabel s j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|s
  · exact r3_unit_origin_on_full_table (r3Frames D) x (commonThirdRaw q) hF hP s j
  · change box (axis (3 : Fin 15))
      (r3PhysicalMid E0 E1 (r3Frames D) x (r3NestedSlots s) j)
      (commonThirdRaw q (r3Third (r3NestedSlots s) j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q)
    rw [r3_third_eq_physical]
    exact r3_physical_origin (r3Frames D) x (commonThirdRaw q) hF hP E0 E1 h0 h1 (r3NestedSlots s) j

theorem r3_source_projection (D : R3Frame) (E0 : R3E0) (E1 : R3E1) (x : Params → ℂ)
    (s : R3Seat) (j : Fin 26) :
    vecMul (r3MixedSource D E0 E1 x s j) (Hc (r3Frames D) x 3) =
       ((r3AllMiddle D (r3FixedS D) (r3FixedE E0 E1) s).map (eval x)).col j := by
  rcases s with s|s
  · have he : Hc (r3Frames D) x 3 =
        (polyHead (b:=66) (s:=40) D (markRows own3)).map (eval x) := by
      exact congrArg (fun T : R3Frame =>
        (polyHead (b:=66) (s:=40) T (markRows own3)).map (eval x)) (r3_frames_three D)
    rw [he]
    exact (unitPoly_col r3Block D s x j).symm
  · rw [common_Hc_eval, r3_frames_three]
    exact r3_nested_physical_eval D E0 E1 x s j

theorem receiver3_single_guard (D : R3Frame) (T : ThirdFrame 3) :
    ∃ (E0 : R3E0) (E1 : R3E1) (den : MvPolynomial JointParams ℂ),
      den≠0 ∧
      (∃ p : JointParams → ℂ, Function.Surjective
        (((commonJointMatrix 3 T (r3AllMiddle D (r3FixedS D) (r3FixedE E0 E1)) r3JointLabel).map (eval p)).mulVec)) ∧
      ∀ p : JointParams → ℂ, eval p den≠0 →
        Function.Surjective
          (((commonJointMatrix 3 T (r3AllMiddle D (r3FixedS D) (r3FixedE E0 E1)) r3JointLabel).map (eval p)).mulVec) →
        Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl))
          (commonThirdRaw (p ∘ Sum.inr)) 3) := by
  obtain ⟨E0,E1,h0,h1⟩ := r3_donor_frames
  obtain ⟨a,ha,hh⟩ := full_chart_gate (r3Frames D)
  let den : MvPolynomial JointParams ℂ :=
    rename Sum.inl a * rename Sum.inr (commonThirdDen 3 T)
  have hd : den≠0 := by
    apply mul_ne_zero
    · exact fun e => ha (rename_injective Sum.inl Sum.inl_injective (e.trans (map_zero _).symm))
    · exact fun e => common_third_den_ne 3 T
        (rename_injective Sum.inr Sum.inr_injective (e.trans (map_zero _).symm))
  obtain ⟨x,q,hxq⟩ := r3_joint_local D (r3FixedS D) (r3FixedE E0 E1) (r3_fixed_disj D) T
  refine ⟨E0,E1,den,hd,⟨Sum.elim x q,hxq⟩,?_⟩
  intro p hp hs
  have he : Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr)=p := by
    funext t; cases t <;> rfl
  have hp' : eval (p ∘ Sum.inl) a * eval (p ∘ Sum.inr) (commonThirdDen 3 T)≠0 := by
    simpa only [den,map_mul,eval_rename] using hp
  obtain ⟨hF,hP⟩ := hh (p ∘ Sum.inl) (left_ne_zero_of_mul hp')
  exact ⟨common_ready_of_joint 3 (r3Frames D) T (p ∘ Sum.inl) (p ∘ Sum.inr)
    (r3AllMiddle D (r3FixedS D) (r3FixedE E0 E1)) r3JointLabel (r3MixedSource D E0 E1 (p ∘ Sum.inl))
    (hF 3) hP (right_ne_zero_of_mul hp') (r3_source_origin D E0 E1 h0 h1 _ _ hF hP)
    (r3_source_projection D E0 E1 _) (he.symm ▸ hs)⟩

theorem receiver3_ready :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      Nonempty (ReceiverReady roster next address y z 3) := by
  let D : R3Frame := finSumFinEquiv
  let T : ThirdFrame 3 := finSumFinEquiv
  obtain ⟨E0,E1,den,hd,⟨p,hp⟩,hread⟩ := receiver3_single_guard D T
  let M : Unit → Matrix (Fin 26 × Fin 39) (R3Seat × Fin 26)
      (MvPolynomial JointParams ℂ) :=
    fun _ => commonJointMatrix 3 T (r3AllMiddle D (r3FixedS D) (r3FixedE E0 E1)) r3JointLabel
  obtain ⟨q,hq,hr⟩ := normalized_common_receiver_open M (fun _ => ⟨p,hp⟩) hd
  exact ⟨midRaw (q ∘ Sum.inl), commonThirdRaw (q ∘ Sum.inr),hread q hq (hr ())⟩

theorem receiver3_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠3 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨y,z,⟨W⟩⟩ := receiver3_ready
  exact ⟨y,z,fun u hu => receiver_ready_supported_tensor roster next address y z 3 W u hu⟩

#print axioms receiver3_full_slice
#print axioms receiver3_single_guard
end
end RectangularH3.SmallWide.Split174
