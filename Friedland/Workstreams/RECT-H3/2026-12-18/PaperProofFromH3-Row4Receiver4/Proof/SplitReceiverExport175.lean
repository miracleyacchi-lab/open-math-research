import SplitReceiverReady174
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split166 RectangularH3.SmallWide.Split174
open RectangularH3.FirstAxes.SixOne
noncomputable section

/-- Data needed to recover a physical receiver at a later shared raw tuple. -/
def ReceiverExport {I : Type} [Fintype I] (g : Fin 15) (T : ThirdFrame g)
    (M : I → Matrix (Fin (66-m g)) (Fin (66-m g)) Poly)
    (lz : I → Fin (66-m g) → Fin 593) : Prop :=
  ∃ den : MvPolynomial JointParams ℂ,
    den≠0 ∧
    (∃ p : JointParams → ℂ, Function.Surjective
      (((commonJointMatrix g T M lz).map (eval p)).mulVec)) ∧
    ∀ p : JointParams → ℂ, eval p den≠0 →
      Function.Surjective (((commonJointMatrix g T M lz).map (eval p)).mulVec) →
      Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl))
        (commonThirdRaw (p ∘ Sum.inr)) g)

theorem common_receiver_export {I : Type} [Fintype I] (g : Fin 15) (F : Frames) (T : ThirdFrame g)
    (M : I → Matrix (Fin (66-m g)) (Fin (66-m g)) Poly)
    (lz : I → Fin (66-m g) → Fin 593)
    (Y : (Params → ℂ) → I → Fin (66-m g) → Coords 66)
    (hl : ∃ p : JointParams → ℂ, Function.Surjective (((commonJointMatrix g T M lz).map (eval p)).mulVec))
    (ho : ∀ (x : Params → ℂ) (q : ThirdParams → ℂ),
      (∀ i, QuotientSplit (labels (midRaw x) (lab roster i)) (Hc F x i)) →
      (∀ i (j : Pick i), (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0) →
      ∀ s j, box (axis g) (Y x s j) (commonThirdRaw q (lz s j)) ∈
        sameRaw roster next address (midRaw x) (commonThirdRaw q))
    (hy : ∀ x s j, vecMul (Y x s j) (Hc F x g)=((M s).map (eval x)).col j) :
    ReceiverExport g T M lz := by
  obtain ⟨a,ha,hh⟩ := full_chart_gate F
  let den : MvPolynomial JointParams ℂ :=
    rename Sum.inl a * rename Sum.inr (commonThirdDen g T)
  have hd : den≠0 := by
    apply mul_ne_zero
    · exact fun e => ha (rename_injective Sum.inl Sum.inl_injective (e.trans (map_zero _).symm))
    · exact fun e => common_third_den_ne g T
        (rename_injective Sum.inr Sum.inr_injective (e.trans (map_zero _).symm))
  refine ⟨den,hd,hl,?_⟩
  intro p hp hs
  have he : Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr)=p := by
    funext t
    cases t <;> rfl
  have hp' : eval (p ∘ Sum.inl) a * eval (p ∘ Sum.inr) (commonThirdDen g T)≠0 := by
    simpa only [den,map_mul,eval_rename] using hp
  obtain ⟨hF,hP⟩ := hh (p ∘ Sum.inl) (left_ne_zero_of_mul hp')
  exact ⟨common_ready_of_joint g F T (p ∘ Sum.inl) (p ∘ Sum.inr)
    M lz (Y (p ∘ Sum.inl)) (hF g) hP (right_ne_zero_of_mul hp')
    (ho _ _ hF hP) (hy _) (he.symm ▸ hs)⟩

theorem common_slice_of_export {I : Type} [Fintype I] {g : Fin 15} {T : ThirdFrame g}
    {M : I → Matrix (Fin (66-m g)) (Fin (66-m g)) Poly}
    {lz : I → Fin (66-m g) → Fin 593} (h : ReceiverExport g T M lz) :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠g → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨den,hd,⟨p,hp⟩,hread⟩ := h
  let J : Unit → Matrix (Fin (66-m g) × Fin (width g)) (I × Fin (66-m g))
      (MvPolynomial JointParams ℂ) := fun _ => commonJointMatrix g T M lz
  obtain ⟨q,hq,hr⟩ := normalized_common_receiver_open J (fun _ => ⟨p,hp⟩) hd
  obtain ⟨W⟩ := hread q hq (hr ())
  exact ⟨_,_,fun u hu => receiver_ready_supported_tensor roster next address _ _ g W u hu⟩

#print axioms common_receiver_export
#print axioms common_slice_of_export
end
end RectangularH3.SmallWide.Split175
