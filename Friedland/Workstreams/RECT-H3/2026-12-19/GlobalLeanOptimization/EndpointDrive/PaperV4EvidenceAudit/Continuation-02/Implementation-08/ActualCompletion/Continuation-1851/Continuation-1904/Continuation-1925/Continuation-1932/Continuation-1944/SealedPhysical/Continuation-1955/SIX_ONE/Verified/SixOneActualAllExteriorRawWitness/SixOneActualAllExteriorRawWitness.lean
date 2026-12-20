import SixOneActualCompletedPhysical
import SixOneActualAllExteriorEval
import SixOneActualPhysicalReframe
import SixOneActualCofactorReframe
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_all_exterior_raw_witness {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool)
    {P : Type} [Fintype P] [DecidableEq P]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (hO : ∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0)
    (hT : eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))
      (actualD1ThirdFrameIndex hk hs hU (d1ActualPacketTarget (i,side)))
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side)))).det ≠ 0)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (hY : let u := actualD1EvenOwner i
      ∀ j, (Y u j).val = ((rawOwnerFrame u).map (eval (p ∘ Sum.inl))).col
        (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)))
    (z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (hz : ∀ l ∈ Set.range (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side))), ∀ c,
      z l c = p (Sum.inr (Sum.inl (l,c))))
    (hFull : let x := p ∘ Sum.inl
      let g := d1ActualPacketTarget (i,side)
      let E := actualD1ThirdFrameIndex hk hs hU g
      let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E (actualD1RemovedEmbed k s g)).map (eval p)
      let Z := fun l t => (F⁻¹.mulVec (z l)) (E.symm (Sum.inr t))
      Surjective (actualD1CompletedPhysical hk hs i side ev rate p Y Z
        (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))).mulVec) :
    ∃ p' : D1PhysicalVar k s U → ℂ,
      Surjective ((actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p')).mulVec := by
  classical
  let u := actualD1EvenOwner i
  let g := d1ActualPacketTarget (i,side)
  let J := Fin (d1ActualM k s u)
  let T := Fin (U - (if g.val%2=0 then 1 else 0))
  let E := actualD1ThirdFrameIndex hk hs hU g
  let rm := actualD1RemovedEmbed k s g
  let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
  let x := p ∘ Sum.inl
  let Q := rawOwnerProjection x g (actualD1OwnerRow hk g)
  let Z (l : ActualD1Label k s) (t : T) := (F⁻¹.mulVec (z l)) (E.symm (Sum.inr t))
  let w d j := eval x (actualD1LiteralRawWeight hk hs i (ev d) j)
  let M := actualD1CompletedPhysical hk hs i side ev rate p Y Z w
  obtain ⟨p',hO',hQ',hY',hz',hF'⟩ := actualD1_reframe_physical_raw hk hs hU g p hO Y z hz
  let x' := p' ∘ Sum.inl
  have hT' : eval p' (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hF',← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact hT
  have hsour (j : J) : ((rawOwnerFrame u).map (eval x')).col
      (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)) =
      ((rawOwnerFrame u).map (eval x)).col (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)) :=
    (hY' u j).trans (hY j)
  choose c hc hscale using actualD1_reframed_literal_cofactor_scale hk hs i x x' hO hO' hQ' hsour
  let ww d j := eval x' (actualD1LiteralRawWeight hk hs i (ev d) j)
  let MM := actualD1CompletedPhysical hk hs i side ev rate p Y Z ww
  let S : (J ⊕ P) ⊕ ActualD1ExteriorOther k s g u → ℂ :=
    Sum.elim (Sum.elim (fun _ => 1) (c ∘ ev)) (fun _ => 1)
  have hScale (q) : S q ≠ 0 := by
    rcases q with (j|d)|e
    · exact one_ne_zero
    · exact hc (ev d)
    · exact one_ne_zero
  have hMat : MM = M * Matrix.diagonal S :=
    actualD1CompletedPhysical_scale hk hs i side ev rate p Y Z w ww
      (c ∘ ev) (fun d j => hscale (ev d) j)
  have hRaw := actualD1AllExteriorNumerator_eval hk hs hU i side ev rate p' (hO' g) hT'
  have hMid (d : Fin 6) (j : Fin (d1ActualM k s d)) (r : Fin (d1ActualK k s g)) :
      ((((rawOwnerFrame g).map (eval x'))⁻¹ * (rawOwnerFrame d).map (eval x')) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk g r)
        (actualD1OwnerMarkPos hk (⟨d,j⟩ : ActualD1Label k s)) = Q (Y d j).val r := by
    change rawOwnerProjection x' g (actualD1OwnerRow hk g)
      (((rawOwnerFrame d).map (eval x')).col (actualD1OwnerMarkPos hk (⟨d,j⟩ : ActualD1Label k s))) r = _
    rw [hQ',hY']
  have hZ (l t) : ((((sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p'))⁻¹).mulVec
      (fun c => p' (Sum.inr (Sum.inl (l,c))))) (E.symm (Sum.inr t)) = Z l t := by
    rw [hF']
    change (F⁻¹.mulVec _) _ = _
    simp only [hz',Z]
  let a := eval x' (rawOwnerFrame (B:=Fin (3*k+s)) g).det
  let b := eval p' (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det
  have hR : (actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p') =
      (a*b) • MM := by
    refine hRaw.trans ?_
    apply congrArg (fun M => (a*b) • M)
    unfold MM actualD1CompletedPhysical
    apply congrArg₂ Matrix.fromCols
    · congr 1
      · funext r j
        exact hMid u j r
      · funext j t
        exact hZ _ _
    · ext r j
      change _ = Q (Y j.1.val j.2).val r.1 * Z (actualD1ExteriorOtherEmbed k s g u j) r.2
      have hm := hMid j.1.val j.2 r.1
      exact congrArg₂ (· * ·) hm (hZ _ _)
  refine ⟨p',?_⟩
  rw [hR,hMat]
  have hdiag : Surjective (Matrix.diagonal S).mulVec := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun q _ => hScale q).isUnit
  intro t
  obtain ⟨v,hv⟩ := hFull ((a*b)⁻¹ • t)
  obtain ⟨y,hy⟩ := hdiag v
  refine ⟨y,?_⟩
  change ((a*b) • (M * Matrix.diagonal S)).mulVec y = t
  rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hy,hv,smul_smul,
    mul_inv_cancel₀ (mul_ne_zero (hO' g) hT'),one_smul]
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_all_exterior_raw_witness
