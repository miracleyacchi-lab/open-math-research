import SplitReceiverExport175
import SplitR2OffGuard173
import SplitR3Close174
import SplitR4Close175

namespace RectangularH3.SmallWide.Split176
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175
open RectangularH3.FirstAxes.SixOne
noncomputable section

/-- The genuine readiness locus contains a nonempty principal open in the
common raw variables. This forgets only the dimensions of a proof witness. -/
def ReceiverOpen (g : Fin 15) : Prop :=
  ∃ Q : MvPolynomial JointParams ℂ, Q≠0 ∧ ∀ p : JointParams → ℂ, eval p Q≠0 →
    Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl))
      (commonThirdRaw (p ∘ Sum.inr)) g)

theorem receiver_open_of_raw {g : Fin 15} {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial JointParams ℂ)) (d : MvPolynomial JointParams ℂ) (hd : d≠0)
    (hr : ∃ x, Function.Surjective ((A.map (eval x)).mulVec))
    (h : ∀ p, eval p d≠0 → Function.Surjective ((A.map (eval p)).mulVec) →
      Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl))
        (commonThirdRaw (p ∘ Sum.inr)) g)) :
    ReceiverOpen g := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨Q,hQ,hR⟩ := receiver_open_witness A x hx
  have hQ' : Q≠0 := fun h0 => hQ (by simp [h0])
  refine ⟨d*Q,mul_ne_zero hd hQ',fun p hp => ?_⟩
  rw [map_mul] at hp
  exact h p (left_ne_zero_of_mul hp) (hR p (right_ne_zero_of_mul hp))

theorem receiver_open_of_export {g : Fin 15} {I : Type} [Fintype I]
    {T : ThirdFrame g} {M : I → Matrix (Fin (66-m g)) (Fin (66-m g)) Poly}
    {lz : I → Fin (66-m g) → Fin 593} (h : ReceiverExport g T M lz) :
    ReceiverOpen g := by
  obtain ⟨d,hd,hr,h⟩ := h
  exact receiver_open_of_raw (commonJointMatrix g T M lz) d hd hr h

theorem common_receiver_opens (S : Finset (Fin 15)) (h : ∀ g ∈ S, ReceiverOpen g) :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g ∈ S, Nonempty (ReceiverReady roster next address y z g) := by
  classical
  let Q (g : Fin 15) : MvPolynomial JointParams ℂ :=
    if hg : g ∈ S then Classical.choose (h g hg) else 1
  have hq (g : Fin 15) (hg : g∈S) : Q g≠0 ∧
      ∀ p : JointParams → ℂ, eval p (Q g)≠0 →
        Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl))
          (commonThirdRaw (p ∘ Sum.inr)) g) := by
    simpa only [Q,dif_pos hg] using Classical.choose_spec (h g hg)
  have hd : (∏ g ∈ S, Q g)≠0 := Finset.prod_ne_zero_iff.mpr fun g hg => (hq g hg).1
  have hex : ∃ p : JointParams → ℂ, eval p (∏ g ∈ S,Q g)≠0 := by
    by_contra! hn
    exact hd (MvPolynomial.funext fun p => by rw [hn,map_zero])
  obtain ⟨p,hp⟩ := hex
  rw [map_prod] at hp
  exact ⟨midRaw (p ∘ Sum.inl),commonThirdRaw (p ∘ Sum.inr),
    fun g hg => (hq g hg).2 p (Finset.prod_ne_zero_iff.mp hp g hg)⟩

theorem open_receiver2 : ReceiverOpen 2 := by
  let D : RectangularH3.SmallWide.Split169.R2FrozenReceiverFrame := finSumFinEquiv
  let T : RectangularH3.SmallWide.Split171.R2ThirdFrame := finSumFinEquiv
  obtain ⟨_,_,den,hd,hr,h⟩ := RectangularH3.SmallWide.Split171.receiver2_single_guard D T
  exact receiver_open_of_raw _ den hd hr h

theorem open_receiver3 : ReceiverOpen 3 := by
  obtain ⟨_,_,den,hd,hr,h⟩ := receiver3_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_raw _ den hd hr h

theorem open_receiver4 : ReceiverOpen 4 := by
  obtain ⟨_,_,h⟩ := receiver4_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

#print axioms common_receiver_opens
#print axioms open_receiver2
#print axioms open_receiver3
#print axioms open_receiver4
end
end RectangularH3.SmallWide.Split176
