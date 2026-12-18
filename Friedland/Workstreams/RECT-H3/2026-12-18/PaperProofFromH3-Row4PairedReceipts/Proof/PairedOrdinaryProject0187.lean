import PairedOrdinaryReceive0187
import PairedOrdinaryMiddle0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

abbrev donorFrame13 : DonorFrame13 := finSumFinEquiv
abbrev donorFrame14 : DonorFrame14 := finSumFinEquiv

abbrev middleMatrix0 := middle0 frame0 frame14 frame15 donorFrame13 donorFrame14

def middleRows0 (x : RawVar 689 71 → ℂ) (s : Fin 44) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit0.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank0OK i))
      (bank0S frame14 frame15 i) (bank0E donorFrame13 donorFrame14 i)
      (unitsEmb (bank0OK i)) (survivorsEmb (bank0OK i)) (bank0 i).cutoff
      ((bank0Order i).symm j) k)) (decodeMiddle0 s)

theorem middleRows0_project (x : RawVar 689 71 → ℂ) (s : Fin 44) (j : Fin 28) :
    vecMul (middleRows0 x s j) (middleChart roster midFrames0 x 0) =
      ((middleMatrix0 s).map (eval x)).col j := by
  rw [middleChart,middlePoly,midFrames0_at0]
  cases hi : decodeMiddle0 s with
  | inl i =>
    simp only [middleRows0,middleMatrix0,middle0,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit0 frame0 i x j).symm
  | inr i =>
    simp only [middleRows0,middleMatrix0,middle0,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank0OK i)
      (bank0S frame14 frame15 i) frame0 (bank0E donorFrame13 donorFrame14 i) (bank0Order i) x j
    dsimp only at hh
    rw [bank0_owner] at hh
    have hm : (markRows (b:=71) ownMiddle0).map (eval x) =
        labels (middleRaw x) ownMiddle0 := by
      funext i k
      change eval x (rawPoly (ownMiddle0 i) k) = x (ownMiddle0 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) frame0 (markRows ownMiddle0)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

theorem receiver0_of_actual_origins
    (h : ∀ (x : RawVar 689 71 → ℂ) (z : ListOf 689 131), ChartsAt roster next midFrames0 x →
      ∀ s j, box (axis (0:Fin 16)) (middleRows0 x s j) (z (mark0 s j)) ∈
        sameRaw roster next addr0 (middleRaw x) z) :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131) roster next addr0 (0:Fin 16)) := by
  apply receiver0_of_physical
  intro s
  exact ⟨middleMatrix0 s, fun x => middleRows0 x s,
    middle0_local frame0 frame14 frame15 donorFrame13 donorFrame14
      frame14_disjoint frame15_disjoint s,
    fun x _ => middleRows0_project x s, fun x z hx => h x z hx s⟩

#print axioms middleRows0_project
#print axioms receiver0_of_actual_origins
end
end RectangularH3.SmallWide.Paired186.Ordinary
