import SixOneActualStitchedPacket
namespace RectangularH3.FirstAxes.SixOne
open Function Polynomial
noncomputable section
variable {k s : ℕ} (hk : 9 ≤ k)
variable (a v : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
variable (b : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)
abbrev actualKinematicPacket : ActualD1Label k s → Fin 6 := fun l => (actualStitchedPacketDatum hk a v b l).target
abbrev actualKinematicShift : ActualD1Label k s → ℂ := fun l => (actualStitchedPacketDatum hk a v b l).node
abbrev actualKinematicSpeed : ActualD1Label k s → ℂ := fun l => (actualStitchedPacketDatum hk a v b l).speed
abbrev actualKinematicVelocity := actualPacketVelocity (actualKinematicPacket hk a v b) (actualKinematicSpeed hk a v b)
abbrev actualKinematicSame := actualSamePacket (actualKinematicPacket hk a v b) id (actualD1Neighbor k s)
abbrev actualKinematicBase : ActualD1Label k s → ℂ := fun l => ((actualKinematicPacket hk a v b l).val : ℂ)
def actualKinematicTau (η : ℂ) (l : ActualD1Label k s) : ℂ := actualKinematicBase hk a v b l + η * actualKinematicShift hk a v b l
theorem actualKinematicTau_sub (η : ℂ) (l m : ActualD1Label k s) :
    actualKinematicTau hk a v b η l - actualKinematicTau hk a v b η m =
      actualKinematicBase hk a v b l - actualKinematicBase hk a v b m +
        η * (actualKinematicShift hk a v b l - actualKinematicShift hk a v b m) := by
  unfold actualKinematicTau
  ring

theorem actualKinematic_off (d : ActualD1Label k s) (j : ActualD1Neighbor k s d) (g : Fin 6)
    (he : actualKinematicSame hk a v b ⟨d,j⟩ = true) (hg : g ≠ actualKinematicPacket hk a v b d) :
    actualKinematicVelocity hk a v b (actualD1Neighbor k s d j) g = actualKinematicVelocity hk a v b d g :=
  actualPacketVelocity_off (actualKinematicPacket hk a v b) id (actualD1Neighbor k s)
    (actualKinematicSpeed hk a v b) d j g he hg

theorem actualEvenPacketDatum_B (i : Fin 3) (l : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    actualEvenPacketDatum hk a v b i l = ((actualD1PhysicalPacketPartitionB (s:=s) hk i).symm l).elim
        (fun j => ⟨d1ActualB i,b i j,b i j⟩) (fun j => ⟨d1ActualA i,a i j,v i j⟩) := by
  unfold actualEvenPacketDatum
  change _ = (Equiv.sumComm _ _ ((actualD1PhysicalPacketPartitionA (s:=s) hk i).symm l)).elim _ _
  cases (actualD1PhysicalPacketPartitionA (s:=s) hk i).symm l <;> rfl

theorem actualKinematic_even_node (ha : ∀ i, Injective (a i)) (hb : ∀ i, Injective (b i))
    (i : Fin 3) (l m : Fin (d1ActualM k s (actualD1EvenOwner i)))
    (h₁ : actualKinematicPacket hk a v b ⟨actualD1EvenOwner i,l⟩ = actualKinematicPacket hk a v b ⟨actualD1EvenOwner i,m⟩)
    (h₂ : actualKinematicShift hk a v b ⟨actualD1EvenOwner i,l⟩ = actualKinematicShift hk a v b ⟨actualD1EvenOwner i,m⟩) : l = m := by
  have hAB : d1ActualA i ≠ d1ActualB i := by
    intro h
    have e : (i,true) = (i,false) := d1ActualPacketTarget_injective h
    cases congrArg Prod.snd e
  dsimp only [actualKinematicPacket,actualKinematicShift] at h₁ h₂
  simp only [actualStitchedPacketDatum_even,actualEvenPacketDatum] at h₁ h₂
  apply (actualD1PhysicalPacketPartitionA (s:=s) hk i).symm.injective
  cases hl : (actualD1PhysicalPacketPartitionA (s:=s) hk i).symm l <;>
    cases hm : (actualD1PhysicalPacketPartitionA (s:=s) hk i).symm m <;>
    simp only [hl,hm,Sum.elim_inl,Sum.elim_inr] at h₁ h₂
  · exact congrArg Sum.inl (ha i h₂)
  · exact False.elim (hAB h₁)
  · exact False.elim (hAB h₁.symm)
  · exact congrArg Sum.inr (hb i h₂)

theorem actualKinematic_neighbor_node (ha : ∀ i, Injective (a i)) (hb : ∀ i, Injective (b i))
    (d : ActualD1Label k s) (j : ActualD1Neighbor k s d)
    (hp : actualKinematicPacket hk a v b (actualD1Neighbor k s d j) = actualKinematicPacket hk a v b d) :
    actualKinematicShift hk a v b (actualD1Neighbor k s d j) ≠ actualKinematicShift hk a v b d := by
  intro hn
  apply actualD1Neighbor_ne k s d j
  rcases d with ⟨g,l⟩
  by_cases ho : ∃ i, actualD1EvenOwner i = g
  · obtain ⟨i,rfl⟩ := ho
    exact congrArg (fun x => Sigma.mk (actualD1EvenOwner i) x) (actualKinematic_even_node hk a v b ha hb i _ _ hp hn)
  · have E : ∀ g : Fin 6, (¬ ∃ i, actualD1EvenOwner i=g) → g.val % 2 = 1 := by decide
    have hodd := E g ho
    change (actualStitchedPacketDatum hk a v b ⟨g,actualD1OmitEquiv k s ⟨g,l⟩ (some j)⟩).node =
      (actualStitchedPacketDatum hk a v b ⟨g,l⟩).node at hn
    rw [actualStitchedPacketDatum_odd hk a v b _ _ hodd, actualStitchedPacketDatum_odd hk a v b _ _ hodd] at hn
    apply congrArg (fun x => Sigma.mk g x)
    apply Fin.ext
    change (((actualD1OmitEquiv k s (⟨g,l⟩ : ActualD1Label k s) (some j)).val : ℕ) : ℂ) =
      (l.val : ℂ) at hn
    exact_mod_cast hn

theorem actualKinematic_guards (ha : ∀ i, Injective (a i)) (hb : ∀ i, Injective (b i)) :
    (∀ t : Sigma (ActualD1Neighbor k s), actualKinematicSame hk a v b t = true →
      actualKinematicBase hk a v b (actualD1Neighbor k s t.1 t.2) - actualKinematicBase hk a v b t.1 = 0) ∧
    (∀ t : Sigma (ActualD1Neighbor k s), (SixOneEta.den (actualKinematicSame hk a v b t)
        (actualKinematicBase hk a v b (actualD1Neighbor k s t.1 t.2) - actualKinematicBase hk a v b t.1)
        (actualKinematicShift hk a v b (actualD1Neighbor k s t.1 t.2) - actualKinematicShift hk a v b t.1)).eval 0 ≠ 0) := by
  constructor
  · rintro ⟨d,j⟩ h
    have hp : actualKinematicPacket hk a v b (actualD1Neighbor k s d j) = actualKinematicPacket hk a v b d := of_decide_eq_true h
    change ((actualKinematicPacket hk a v b (actualD1Neighbor k s d j)).val : ℂ) - ((actualKinematicPacket hk a v b d).val : ℂ) = 0
    rw [hp,sub_self]
  · rintro ⟨d,j⟩
    by_cases hp : actualKinematicPacket hk a v b (actualD1Neighbor k s d j) = actualKinematicPacket hk a v b d
    · simp only [actualSamePacket,id_eq,hp,decide_true,SixOneEta.den,if_true,eval_C]
      exact sub_ne_zero.mpr (actualKinematic_neighbor_node hk a v b ha hb d j hp)
    · have hn : actualKinematicBase hk a v b (actualD1Neighbor k s d j) ≠ actualKinematicBase hk a v b d := by
        intro h
        apply hp
        apply Fin.ext
        exact_mod_cast h
      simpa [actualSamePacket,hp,SixOneEta.den] using sub_ne_zero.mpr hn

def actualKinematicReceiverEquiv : (Fin 3 × Bool) ≃ Fin 6 := Equiv.ofBijective d1ActualPacketTarget (by decide)
def actualKinematicP (q : Fin 3 × Bool) : Type := Fin (if q.2 then d1ActualPA k s q.1 else d1ActualPB k s q.1)
def actualKinematicDonor (q : Fin 3 × Bool) : actualKinematicP (k:=k) (s:=s) q ↪ ActualD1Label k s := by
  rcases q with ⟨i,q⟩
  cases q
  · exact ⟨fun j => ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionB hk i) (.inl j)⟩,
      fun _ _ he => Sum.inl.inj ((actualD1PhysicalPacketPartitionB hk i).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2))⟩
  · exact ⟨fun j => ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionA hk i) (.inl j)⟩,
      fun _ _ he => Sum.inl.inj ((actualD1PhysicalPacketPartitionA hk i).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2))⟩
theorem actualKinematicDonor_target (q : Fin 3 × Bool) (j : actualKinematicP (k:=k) (s:=s) q) :
    actualKinematicPacket hk a v b (actualKinematicDonor hk q j) = d1ActualPacketTarget q := by
  rcases q with ⟨i,q⟩
  cases q
  · change (actualStitchedPacketDatum hk a v b ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionB hk i) (.inl j)⟩).target = d1ActualB i
    rw [actualStitchedPacketDatum_even,actualEvenPacketDatum_B,Equiv.symm_apply_apply]
    rfl
  · change (actualStitchedPacketDatum hk a v b ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionA hk i) (.inl j)⟩).target = d1ActualA i
    rw [actualStitchedPacketDatum_even]
    unfold actualEvenPacketDatum
    rw [Equiv.symm_apply_apply]
    rfl
def actualKinematicLD (g : Fin 6) : actualKinematicP (k:=k) (s:=s) (actualKinematicReceiverEquiv.symm g) ↪ ActualD1Label k s :=
  actualKinematicDonor hk (actualKinematicReceiverEquiv.symm g)
theorem actualKinematicLD_target (g : Fin 6) (j : actualKinematicP (k:=k) (s:=s) (actualKinematicReceiverEquiv.symm g)) :
    actualKinematicPacket hk a v b (actualKinematicLD hk g j) = g :=
  (actualKinematicDonor_target hk a v b _ j).trans (actualKinematicReceiverEquiv.apply_symm_apply g)
end
end RectangularH3.FirstAxes.SixOne
