import SixOneActualReceiverCommonRaw
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem actualD1_all_receivers_common_raw_invertible {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7)
    (D : MvPolynomial (D1PhysicalVar k s U) ℂ) (hD : D ≠ 0) :
    ∃ (nodeA speedA : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
      (nodeB : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
      (p : D1PhysicalVar k s U → ℂ),
      (∀ i, Injective (nodeA i)) ∧ (∀ i, Injective (nodeB i)) ∧ eval p D ≠ 0 ∧
      (∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      (∀ v, eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) v (actualD1ThirdFrameIndex hk hs hU v)
        (actualD1RemovedEmbed k s v)).det ≠ 0) ∧
      ∀ q : D1ReceiverPacket,
        Surjective ((actualD1ReceiverRawFamily hk hs hU nodeA speedA nodeB q).map (eval p)).mulVec := by
  classical
  let A (v : Fin 6) : MvPolynomial (D1PhysicalVar k s U) ℂ :=
    rename Sum.inl (rawOwnerFrame (B:=Fin (3*k+s)) v).det
  let B (v : Fin 6) : MvPolynomial (D1PhysicalVar k s U) ℂ :=
    (sourceSharedThirdFrame (B:=Fin (3*k+s)) v (actualD1ThirdFrameIndex hk hs hU v)
      (actualD1RemovedEmbed k s v)).det
  have hA (v : Fin 6) : A v ≠ 0 := fun he =>
    rawOwnerFrame_det_ne (B:=Fin (3*k+s)) v
      (rename_injective _ Sum.inl_injective (he.trans (map_zero _).symm))
  have hB (v : Fin 6) : B v ≠ 0 := by
    obtain ⟨p,_,hp,_⟩ := sourceSharedThird_identity_witness (B:=Fin (3*k+s)) v
      (actualD1ThirdFrameIndex hk hs hU v) (actualD1RemovedEmbed k s v) 0 0
    intro he
    have hh := congrArg (MvPolynomial.eval p) he
    change eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) v (actualD1ThirdFrameIndex hk hs hU v)
      (actualD1RemovedEmbed k s v)).det = _ at hh
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hp,Matrix.det_one,map_zero] at hh
    exact one_ne_zero hh
  have hguard : D * (∏ v,A v) * ∏ v,B v ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun v _ => hA v))
      (Finset.prod_ne_zero_iff.mpr fun v _ => hB v)
  obtain ⟨nodeA,speedA,nodeB,p,hnA,hnB,hp,hRank⟩ :=
    actualD1_all_receivers_common_raw hk hs hU _ hguard
  rw [map_mul,map_mul,map_prod,map_prod] at hp
  obtain ⟨hDA,hBp⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hD',hAp⟩ := mul_ne_zero_iff.mp hDA
  refine ⟨nodeA,speedA,nodeB,p,hnA,hnB,hD',?_,?_,hRank⟩
  · intro v
    have h := Finset.prod_ne_zero_iff.mp hAp v (Finset.mem_univ v)
    simpa only [A,eval_rename] using h
  · intro v
    exact Finset.prod_ne_zero_iff.mp hBp v (Finset.mem_univ v)
end
end RectangularH3.FirstAxes.SixOne
