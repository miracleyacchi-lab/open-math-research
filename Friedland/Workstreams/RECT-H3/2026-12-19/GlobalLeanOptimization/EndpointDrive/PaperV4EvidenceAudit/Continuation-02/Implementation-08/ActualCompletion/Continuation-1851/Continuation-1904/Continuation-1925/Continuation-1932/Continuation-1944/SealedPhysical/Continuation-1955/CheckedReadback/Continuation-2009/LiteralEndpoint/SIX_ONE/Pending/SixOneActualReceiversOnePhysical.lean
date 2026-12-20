import SixOneActualReceiverCommonInvertible
import SixOneActualRawReceiverPhysical
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

def actualD1PacketReceiverEquiv : D1ReceiverPacket ≃ Fin 6 :=
  Equiv.ofBijective d1ActualPacketTarget (by decide)

def actualD1ReceiverCompletedFamily {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (nodeA speedA : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
    (nodeB : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (q : D1ReceiverPacket)
    (frame : let g := d1ActualPacketTarget q
      let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
      ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
        (fun v => Set.range (actualD1RemovedEmbed k s v)) z g) ≃ₗ[ℂ]
            (Fin (d1ActualThirdWidth U g) → ℂ)) :
    let g := d1ActualPacketTarget q
    let u := actualD1EvenOwner q.1
    let L := Fin (d1ActualM k s u)
    let P := Fin (if q.2 then d1ActualPA k s q.1 else d1ActualPB k s q.1)
    Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
      ((L ⊕ P) ⊕ ActualD1ExteriorOther k s g u) ℂ := by
  rcases q with ⟨i,b⟩
  cases b
  · let g := d1ActualB i
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev d := Q (Sum.inl d)
    let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
    let ext (f : Fin (d1ActualPB k s i) → ℂ) l := (Q.symm l).elim f (fun _ => 0)
    exact actualD1CompletedPhysical hk hs i false ev
      (actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext (nodeB i)) (ext (nodeB i))) p Y
      (fun l => frame ((SixOneThirdRemoved.removed R z g).mkQ (z l)))
      (fun d j => eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j))
  · let g := d1ActualA i
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev d := Q (Sum.inl d)
    let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
    let ext (f : Fin (d1ActualPA k s i) → ℂ) l := (Q.symm l).elim f (fun _ => 0)
    exact actualD1CompletedPhysical hk hs i true ev
      (actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext (nodeA i)) (ext (speedA i))) p Y
      (fun l => frame ((SixOneThirdRemoved.removed R z g).mkQ (z l)))
      (fun d j => eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j))

theorem actualD1_all_receivers_one_physical {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7)
    (D : MvPolynomial (D1PhysicalVar k s U) ℂ) (hD : D ≠ 0) :
    ∃ (nodeA speedA : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
      (nodeB : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
      (p : D1PhysicalVar k s U → ℂ),
      (∀ i, Injective (nodeA i)) ∧ (∀ i, Injective (nodeB i)) ∧ eval p D ≠ 0 ∧
      (∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      (∀ v, eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) v
        (actualD1ThirdFrameIndex hk hs hU v) (actualD1RemovedEmbed k s v)).det ≠ 0) ∧
      ∃ (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
          (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
        (frame : (g : Fin 6) →
          ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
            (fun v => Set.range (actualD1RemovedEmbed k s v))
            (fun l c => p (Sum.inr (Sum.inl (l,c)))) g) ≃ₗ[ℂ]
            (Fin (d1ActualThirdWidth U g) → ℂ)),
      (∀ v j, (Y v j).val = ((rawOwnerFrame v).map (eval (p ∘ Sum.inl))).col
        (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s))) ∧
      ∀ q : D1ReceiverPacket,
        Surjective (actualD1ReceiverCompletedFamily hk hs nodeA speedA nodeB p Y
          q (frame (d1ActualPacketTarget q))).mulVec := by
  classical
  obtain ⟨nodeA,speedA,nodeB,p,hnA,hnB,hp,hO,hT,hRank⟩ :=
    actualD1_all_receivers_common_raw_invertible hk hs hU D hD
  let x := p ∘ Sum.inl
  have hb (v : Fin 6) : ∃ Y : Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection x v (actualD1OwnerRow hk v))),
      ∀ j, (Y j).val = ((rawOwnerFrame v).map (eval x)).col
        (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s)) := by
    let F := (rawOwnerFrame v).map (eval x)
    have hF : F.det ≠ 0 := by
      change ((rawOwnerFrame v).map (eval x)).det ≠ 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hO v
    exact physicalKernelBasis_from_matrix_layout F hF (actualD1OwnerIndex hk v)
  choose Y hY using hb
  have hf (q : D1ReceiverPacket) :
      ∃ fr : ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
            (fun v => Set.range (actualD1RemovedEmbed k s v))
            (fun l c => p (Sum.inr (Sum.inl (l,c)))) (d1ActualPacketTarget q)) ≃ₗ[ℂ]
            (Fin (d1ActualThirdWidth U (d1ActualPacketTarget q)) → ℂ),
        Surjective (actualD1ReceiverCompletedFamily hk hs nodeA speedA nodeB p Y q fr).mulVec := by
    rcases q with ⟨i,b⟩
    cases b
    · exact actualD1_raw_receiver_to_completed_physical hk hs hU i false _ _ p
        (hO (d1ActualB i)) (hT (d1ActualB i)) Y hY (hRank (i,false))
    · exact actualD1_raw_receiver_to_completed_physical hk hs hU i true _ _ p
        (hO (d1ActualA i)) (hT (d1ActualA i)) Y hY (hRank (i,true))
  choose fr hfr using hf
  let e := actualD1PacketReceiverEquiv
  let frame (g : Fin 6) :
      ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
        (fun v => Set.range (actualD1RemovedEmbed k s v))
        (fun l c => p (Sum.inr (Sum.inl (l,c)))) g) ≃ₗ[ℂ] (Fin (d1ActualThirdWidth U g) → ℂ) :=
    cast (by rw [show d1ActualPacketTarget (e.symm g) = g from e.apply_symm_apply g]) (fr (e.symm g))
  refine ⟨nodeA,speedA,nodeB,p,hnA,hnB,hp,hO,hT,Y,frame,hY,?_⟩
  intro q
  have hframe : frame (d1ActualPacketTarget q) = fr q := by
    change frame (e q) = _
    unfold frame
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have hx (a b : D1ReceiverPacket) (hh : a=b) : HEq (fr a) (fr b) := by
      subst b
      rfl
    exact hx _ _ (e.symm_apply_apply q)
  rw [hframe]
  exact hfr q
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_all_receivers_one_physical
