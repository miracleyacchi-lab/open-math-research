import ThirdG9MixedLiteralReadback1741
import ThirdG9OddNativeEdge1328
import ThirdG9OddRetainedSelector1328

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- Consumes the typed proofs for the actual two books. The accepted
paired-raw theorem chooses one original raw tuple, not two independent
physical points. -/
theorem g9_mixed_literal_local1741 {a b u v t q R c : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (T : G9MixedLiteralTags1741 F)
    (hSa : t-q≤a) (hSb : t-q≤b) (ha : 1≤a) (hb : 1≤b)
    (hTarget : ∀ i k, k∈F.target i → F.star i=some (F.recv k))
    (hCH : ∀ i∈F.chosen, F.target i={F.Q}) (hBridge : F.target F.pen={F.P,F.Q})
    (hRP : F.RankP a b) (hRQ : F.RankQ a b) : F.Local a b := by
  classical
  have hAxes : F.P≠F.Q ∧ F.recv F.P=F.recv F.Q ∧
      g9LiteralBinReceivers0857 F.recv (F.recv F.P)={F.P,F.Q} :=
    g9_mixed_receiver_rows1521 F.hc F.hu
  obtain ⟨eP,eQ,heL,heK,heR⟩ := g9_odd_native_edge1328 F.hR F.hc F.two F.d
  have hSelP := g9_odd_retained_selector1328 F.own F.key F.WP F.chosenP F.P F.target
    (fun x hx => (Finset.mem_filter.mp hx).2) false (fun e => T.tagP (.inr (.inl e))) T.ordP
  have hSelQ := g9_odd_retained_selector1328 F.own F.key F.WQ F.chosen F.Q F.target hCH true
    (fun e => T.tagQ (.inr (.inl e))) T.ordQ
  let σP : Fin (t-q) ⊕ Fin (a-(t-q)) ≃ Fin a :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hSa))
  let τP : Fin (t-q) ⊕ Fin (b-(t-q)) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hSb))
  let σQ : Fin 1 ⊕ Fin (a-1) ≃ Fin a :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
  let τQ : Fin 1 ⊕ Fin (b-1) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb))
  exact g9_odd_actual_pair_local1328 (S:=F.S)
    (OP:=Fin F.WP.card) (OQ:=Fin F.WQ.card) (EP:=F.EP) (EQ:=F.EQ)
    (IP:=Fin (a-(t-q))) (JP:=Fin (b-(t-q))) (IQ:=Fin (a-1)) (JQ:=Fin (b-1))
    F.recv (F.recv F.P) F.P F.Q hAxes.1 rfl hAxes.2.1.symm
    F.own F.star F.target hTarget F.l F.k F.rev F.pen F.last
    σP τP σQ τQ T.tagP.toEmbedding T.tagQ.toEmbedding F.a0 0
    (T.p0.trans T.qBeta.symm) (T.q0.trans T.pAlpha.symm) T.p1 T.q1 T.p2 T.q2
    Subtype.val g9NormalizedNativeL1034 g9NormalizedNativeK1034 (fun e => e.val.2)
    Subtype.val g9NormalizedNativeL1034 g9NormalizedNativeK1034 (fun e => !e.val.2)
    T.ownP T.ownQ (fun e => (hSelP e).1) (fun e => (hSelP e).2.1)
    (fun e => (hSelP e).2.2.1) (fun e => (hSelP e).2.2.2)
    (fun e => (hSelQ e).1) (fun e => (hSelQ e).2.1)
    (fun e => (hSelQ e).2.2.1) (fun e => (hSelQ e).2.2.2)
    eP eQ hBridge heL heK heR hRP hRQ

end
end RectangularH3.ThirdG9
