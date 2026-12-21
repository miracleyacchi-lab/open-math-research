import CyclicAllLiteralPlan0134
import G29OneTargetGroupSupport
import G29OneTargetPackageFill
import G29OneTargetReserveRead

namespace RectangularH3.G29OneTarget
open Matrix

variable {g : Fin 25} (data : ActualReceiverData0134 g)

private theorem reserve_at_most_one0134 (i v : Nat) :
    recvReserve0134 data i v=[] ∨ ∃ z, recvReserve0134 data i v=[z] := by
  have hN : ((recvReserve0134 data i v).map (fun z => (z.donor,z.coordinate))).Nodup :=
    data.unique.sublist ((List.filter_sublist : List.Sublist (recvReserve0134 data i v) (reserved g.val)).map _)
  cases h : recvReserve0134 data i v with
  | nil => exact Or.inl rfl
  | cons a L =>
    cases L with
    | nil => exact Or.inr ⟨a,rfl⟩
    | cons b L =>
      have ha : a ∈ recvReserve0134 data i v := by rw [h]; exact List.mem_cons_self
      have hb : b ∈ recvReserve0134 data i v := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
      have hh := recvReserve_unique0134 data i v ha hb
      rw [h,hh] at hN
      simp only [List.map_cons] at hN
      exact ((List.nodup_cons.mp hN).1 List.mem_cons_self).elim

theorem reserve_label_cost0134 (i : Fin 25) (v : CoordG g) :
    ((recvReserve0134 data i.val v.val).map Reserved.cost).sum =
      match recvReserveLabel0134 data i v with
      | none => 0
      | some _ => 1+d i.val := by
  classical
  rcases reserve_at_most_one0134 data i.val v.val with h|⟨z,hz⟩
  · simp [recvReserveLabel0134,h]
  · have him : z ∈ recvReserve0134 data i.val v.val := by rw [hz]; exact List.mem_singleton_self z
    have hs := recvReserve_spec0134 data him
    have hne : recvReserve0134 data i.val v.val ≠ [] := by rw [hz]; simp
    have hb := recvReservationBound0134 data hs.1
    have hju : z.localLabel < M i.val := hs.2.1 ▸ hb.2.2.2.1
    have hr : (⟨i.val,z.localLabel,v.val,z.cost⟩ : Reserved) ∈ reserved g.val := by
      have hh : z = ⟨i.val,z.localLabel,v.val,z.cost⟩ := by
        cases z
        congr <;> simp_all
      exact hh ▸ hs.1
    have hc := (actual_reserved_group (g:=g) i ⟨z.localLabel,hju⟩ v.val z.cost hr).2
    have hd : (recvReserveLabel0134 data i v).isSome = true := by
      simp [recvReserveLabel0134,hne]
    cases heq : recvReserveLabel0134 data i v with
    | none => simp [heq] at hd
    | some a => simp [hz,hc]

def RecvIndex0134 (s : Fin 23) (v : CoordG g) (r : Option (CoefI (NewY g s))) : Type :=
  match r with
  | none => Fin (recvFill0134 data (NewY g s).val v.val).length
  | some _ => (Unit ⊕ KernelD (NewY g s) (OldY g s)) ⊕
      Fin (recvFill0134 data (NewY g s).val v.val).length

instance (s) (v) (r) : Fintype (RecvIndex0134 data s v r) := by
  cases r <;> unfold RecvIndex0134 <;> infer_instance

theorem kernel_dim_reverse0134 (s : Fin 23) :
    M (NewY g s).val-(47-M (OldY g s).val)=d (NewY g s).val := by
  have hn : next (NewY g s).val = (OldY g s).val := reverse_next g s
  unfold d
  rw [hn]
  have hh := (cyclic_dimensions (OldY g s)).1
  rcases hh with h|h <;> omega

theorem recvIndex_card0134 (s : Fin 23) (v : CoordG g) :
    Fintype.card (RecvIndex0134 data s v (recvReserveLabel0134 data (NewY g s) v))=recvAdd0134 data s v := by
  have h := reserve_label_cost0134 data (NewY g s) v
  unfold recvAdd0134 recvDemand0134 partitionDemand0027
  change Fintype.card (RecvIndex0134 data s v (recvReserveLabel0134 data (NewY g s) v)) =
      ((recvReserve0134 data (NewY g s).val v.val).map Reserved.cost).sum +
        (recvFill0134 data (NewY g s).val v.val).length
  rw [h]
  let k := (recvFill0134 data (NewY g s).val v.val).length
  cases hr : recvReserveLabel0134 data (NewY g s) v with
  | none =>
    change (Fintype.card (Fin k)) = 0+k
    simp
  | some u =>
    change Fintype.card ((Unit ⊕ Fin (M (NewY g s).val-(47-M (OldY g s).val))) ⊕ Fin k) =
      1+d (NewY g s).val+k
    simp [kernel_dim_reverse0134]

noncomputable def recvCoeffByIndex0134 (s : Fin 23) (v : CoordG g)
    (N : FrameN (NewY g s) (OldY g s)) (r : Option (CoefI (NewY g s))) :
    RecvIndex0134 data s v r → CoefI (NewY g s) → ℂ := by
  classical
  cases r with
  | none => exact (fun j => Pi.single (recvFillEmbed0134 data (NewY g s) v j) 1)
  | some u =>
    exact (reserveAndFillCoeffs u
      {j | nativeGroup2342 (NewY g s) j = nativeGroup2342 (NewY g s) u}
      (fun j a => N a j) (recvFillEmbed0134 data (NewY g s) v))

theorem recvCoeffByIndex_independent0134 (s : Fin 23) (v : CoordG g)
    (F : FrameF (NewY g s) (OldY g s))
    (N : FrameN (NewY g s) (OldY g s))
    (hF : ∀ e : Fin (47-M (OldY g s).val) ↪ CoefI (NewY g s),
      Function.Injective (F.submatrix id e).mulVec)
    (hN : Function.Injective N.mulVec) (hker : ∀ x, F.mulVec (N.mulVec x)=0) :
    LinearIndependent ℂ (recvCoeffByIndex0134 data s v N (recvReserveLabel0134 data (NewY g s) v)) := by
  classical
  let i := NewY g s
  let hfill := recvFillEmbed0134 data i v
  change LinearIndependent ℂ (recvCoeffByIndex0134 data s v N (recvReserveLabel0134 data i v))
  cases h : recvReserveLabel0134 data i v with
  | none =>
    change LinearIndependent ℂ (fun j : Fin (recvFill0134 data i.val v.val).length =>
      (Pi.single (hfill j) 1 : CoefI i → ℂ))
    simpa only [Function.comp_def,Pi.basisFun_apply] using
      (Pi.basisFun ℂ (CoefI i)).linearIndependent.comp hfill hfill.injective
  | some u =>
    obtain ⟨w,hw⟩ := recvReserveLabel_actual0134 data i v u h
    have hg := (actual_reserved_group (g:=g) i u v.val w hw).1
    have hnf (j) : nativeGroup2342 i (hfill j) ≠ nativeGroup2342 i u := by
      intro hEq
      have hb := recvFillEmbed_actual0134 data i v j
      have hx := (literal_fill_checked g.val data.fill data.checked).2.2 _ _ _ hb
      exact hx.2.2.2.2 (native_reserved_of_group i _ (hEq.trans hg))
    have hnxt : next i.val = (OldY g s).val := reverse_next g s
    have hlocal (F : Matrix (Fin (47-M (next i.val))) (CoefI i) ℂ)
        (hF : ∀ e : Fin (47-M (next i.val)) ↪ CoefI i,
           Function.Injective (F.submatrix id e).mulVec)
        (hkn : ∀ x, F.mulVec (N.mulVec x)=0) :
        LinearIndependent ℂ (fun j (a : {a : CoefI i // nativeGroup2342 i a = nativeGroup2342 i u ∧ a≠u}) => N a.val j) :=
      native_actual_group_kernel2342 i u F N hF hN hkn
    rw [hnxt] at hlocal
    exact reserve_and_fill_independent u
      {j | nativeGroup2342 i j = nativeGroup2342 i u} rfl (fun j a => N a j)
      (hlocal F hF hker) hfill hnf

noncomputable def recvIndexEquiv0134 (s : Fin 23) (v : CoordG g) :
    RecvIndex0134 data s v (recvReserveLabel0134 data (NewY g s) v) ≃ Fin (recvAdd0134 data s v) :=
  (Fintype.equivFin _).trans (finCongr (recvIndex_card0134 data s v))

noncomputable def recvNativePackage0134 : NativeCoefPack g (recvAdd0134 data) :=
  fun s N v j => recvCoeffByIndex0134 data s v N _ ((recvIndexEquiv0134 data s v).symm j)

theorem recvNativePackage_valid0134 : PackageValid (recvNativePackage0134 data) := by
  intro s F N hF hN hK v
  exact (recvCoeffByIndex_independent0134 data s v F N hF hN hK).comp _ (recvIndexEquiv0134 data s v).symm.injective

#print axioms recvNativePackage_valid0134
end RectangularH3.G29OneTarget
