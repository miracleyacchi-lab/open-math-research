import EarlyPhysicalPacketPlanCore96

namespace RectangularH3.EarlyTransport46

/-- Flatten the actual consecutive paid prefix and the Hall batch suffix
into one roster, without making a second choice of route or intervals. -/
noncomputable def paidResidualPacketPlan96 {n a P : ℕ} {I : Type}
    (p : Fin n ↪ Fin a) (S : I → ℕ) (Q : Fin a → ℕ) (e : ℕ → ℤ)
    (ok : I → Fin a → Prop) (hP : 0 < P)
    (Qr : Fin a → ℕ)
    (hq : ∀ g, (targetPaid92 p Q e P g).toNat + Qr g = Q g)
    (dq : ∀ g, P ∣ Qr g)
    (route : (Σ g, Fin (Q g)) ≃ (Σ i, Fin (S i))) (legal : ∀ x, ok (route x).1 x.1)
    (size : ∀ t : PhysicalPaidEdge93 p, paidEdgeCost93 Q e P t = 0 ∨
      P ≤ paidEdgeCost93 Q e P t ∧ paidEdgeCost93 Q e P t ≤ 2*P-1)
    (sp : PhysicalPaidEdge93 p → I) (sr : (Σ g, Fin (Qr g/P)) → I)
    (paidDst : (Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t)) ↪
      (Σ g, Fin (Q g)))
    (hpaid : ∀ u, (paidDst u).1 = paidEdgeDst93 p u.1 ∧
      (paidDst u).2.val = paidTargetStart95 e u.1+u.2.val ∧
      (paidDst u).2.val < (targetPaid92 p Q e P (paidDst u).1).toNat ∧
      (route (paidDst u)).1 = sp u.1)
    (hexh : ∀ x : Σ g, Fin (Q g), x.2.val < (targetPaid92 p Q e P x.1).toNat →
      x ∈ Set.range paidDst)
    (hres : ∀ (g : Fin a) (k : Fin (Qr g/P)) (t : Fin P),
      (route ⟨g,residualReceiverPos96 hq dq g k t⟩).1 = sr ⟨g,k⟩) :
    PhysicalPacketPlan96 S Q P ok := by
  classical
  let T := PhysicalPaidEdge93 p
  let R := Σ g, Fin (Qr g/P)
  let V := fun g => (targetPaid92 p Q e P g).toNat
  let sz := Sum.elim (paidEdgeCost93 (p:=p) Q e P) (fun _ : R => P)
  let dst := Sum.elim (paidEdgeDst93 p) (fun r : R => r.1)
  let st := Sum.elim (paidTargetStart95 (p:=p) e) (fun r : R => V r.1 + r.2.val*P)
  let pay : (Σ t : T, Fin (paidEdgeCost93 Q e P t)) → (Σ g, Fin (V g)) :=
    fun u => ⟨(paidDst u).1,⟨(paidDst u).2.val,(hpaid u).2.2.1⟩⟩
  let inc : (Σ g, Fin (V g)) → (Σ g, Fin (Q g)) := fun x =>
    ⟨x.1,⟨x.2.val, by have h := x.2.isLt; have hh : V x.1 + Qr x.1 = Q x.1 := hq x.1; omega⟩⟩
  have hInc (u : Σ t : T, Fin (paidEdgeCost93 Q e P t)) : inc (pay u) = paidDst u := by
    exact (Sigma.eta (paidDst u))
  have hPadI : Function.Injective pay := fun _ _ h =>
    paidDst.injective ((hInc _).symm.trans ((congrArg inc h).trans (hInc _)))
  have hPadS : Function.Surjective pay := by
    intro x
    have hx : (inc x).2.val < V (inc x).1 := x.2.isLt
    obtain ⟨u,hu⟩ := hexh (inc x) hx
    refine ⟨u,?_⟩
    have h := (hInc u).trans hu
    have hfst : (pay u).1 = x.1 := congrArg (fun x : Σ g, Fin (Q g) => x.1) h
    have hval : (pay u).2.val = x.2.val := congrArg (fun x : Σ g, Fin (Q g) => x.2.val) h
    apply Sigma.ext hfst
    exact (Fin.heq_ext_iff (congrArg V hfst)).mpr hval
  let pad := Equiv.ofBijective pay ⟨hPadI,hPadS⟩
  let rad : (Σ r : R, Fin P) ≃ (Σ g, Fin (Qr g)) :=
    (Equiv.sigmaAssoc (fun (_ : Fin a) _ => Fin P)).trans
      (Equiv.sigmaCongrRight (fun g =>
        (Equiv.sigmaEquivProd (Fin (Qr g/P)) (Fin P)).trans (batchNumber (dq g))))
  let join : ((Σ g, Fin (V g)) ⊕ (Σ g, Fin (Qr g))) ≃ (Σ g, Fin (Q g)) :=
    (Equiv.sigmaSumDistrib (fun g => Fin (V g)) (fun g => Fin (Qr g))).symm.trans
      (Equiv.sigmaCongrRight (fun g => finSumFinEquiv.trans (finCongr (hq g))))
  let addr := (Equiv.sumSigmaDistrib (fun u => Fin (sz u))).trans
    ((Equiv.sumCongr pad rad).trans join)
  have hpaddr (t : T) (i : Fin (paidEdgeCost93 Q e P t)) :
      addr ⟨Sum.inl t,i⟩ = paidDst ⟨t,i⟩ := hInc ⟨t,i⟩
  have hraddr (g : Fin a) (k : Fin (Qr g/P)) (i : Fin P) :
      addr ⟨Sum.inr ⟨g,k⟩,i⟩ = ⟨g,residualReceiverPos96 hq dq g k i⟩ := rfl
  refine ⟨T ⊕ R,sz,dst,Sum.elim sp sr,st,addr,route,?_,?_,?_,legal⟩
  · rintro (t|r)
    · exact size t
    · change P = 0 ∨ P ≤ P ∧ P ≤ 2*P-1
      exact Or.inr ⟨le_rfl,by omega⟩
  · rintro (t|⟨g,k⟩) i
    · rw [hpaddr t i]
      exact ⟨(hpaid ⟨t,i⟩).1,(hpaid ⟨t,i⟩).2.1⟩
    · rw [hraddr g k i]
      exact ⟨rfl,by
        change V g + (batchNumber (dq g) (k,i)).val = (V g+k.val*P)+i.val
        exact (congrArg (fun x => V g + x) (batchNumber_value96 (dq g) k i)).trans
          (Nat.add_assoc _ _ _).symm⟩
  · rintro (t|⟨g,k⟩) i
    · rw [hpaddr t i]
      exact (hpaid ⟨t,i⟩).2.2.2
    · rw [hraddr g k i]
      exact hres g k i

#print axioms paidResidualPacketPlan96
end RectangularH3.EarlyTransport46
