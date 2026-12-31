import QRActualNativeGridOfOrbitV7_2039
import SelectedActualFBV3NativeBank2039

/- SOURCE ONLY. The planned selected module imports only exact original
   declarations and their checked dependencies, not an enlarged bank axiom.
   The accepted old V.3 uses a stronger *aliased* physical bank. It
   embeds into the already accepted per-row broad orbit by setting one
   genuine direction of each private row to zero and retaining its
   original physical direction. No local V.4 witness is used. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem qrFullOwnedPoly_nativeAlias2039 {a b r:ℕ} {K R B O:Type}
    (mark:K↪Fin r) (dy:K→B→Fin b→ℂ) (dx:R→Fin a→ℂ) :
    qrFullOwnedPoly2039 (O:=O) mark (fun _ _=>0) dy (fun ri _=>dx ri) (fun _ _=>0) =
      (show Matrix (HighRealRows2227 K R B) (Fin a×Fin b) (QRRawP2039 a b r O) from
        high_real_alias_poly2227 (O:=O) mark dy dx) := by
  funext row z
  change (match row with
    | .inl ib => qrOwnerPoly2039 (O:=O) mark ib.1 0 (dy ib.1 ib.2) z
    | .inr (.inl ri) => qrOwnerPoly2039 (O:=O) mark ri.2 (dx ri.1) 0 z
    | .inr (.inr ij) => qrSharedPoly2039 (O:=O) mark ij.val.1 ij.val.2 z) =
      high_real_alias_poly2227 (O:=O) mark dy dx row z
  rcases row with ib|ri
  · rcases ib with ⟨i,j⟩
    simp [qrOwnerPoly2039,high_real_alias_poly2227,high_full_alias_index2227,Matrix.submatrix,high_true_arm_alias2227,paperRawX1716,paperRawY1716]
  · rcases ri with ri|ij
    · rcases ri with ⟨j,i⟩
      simp [qrOwnerPoly2039,high_real_alias_poly2227,high_full_alias_index2227,Matrix.submatrix,high_true_arm_alias2227,paperRawX1716,paperRawY1716]
    · rcases ij with ⟨⟨i,j⟩,hij⟩
      rfl

/-- Exact original bank implies the genuine broad orbit at the same
    mark set, same raw u, same N and original ambient radial kernel. -/
theorem qrOriginalOrbitSeed_of_nativeBank2039 {a b c r k:ℕ}
    (mark:Fin k↪Fin r)
    (bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin k)
      (Fin (a-k)) (Fin (b-k)) mark) :
    QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark := by
  intro q hq
  obtain ⟨dy,dx,v,N,rad,inj,kerq,ev⟩:=bank q hq
  refine ⟨fun _ _=>0,dy,fun ri _=>dx ri,fun _ _=>0,v,N,rad,inj,kerq,?_⟩
  rw [qrFullOwnedPoly_nativeAlias2039]
  exact ev

#print axioms qrFullOwnedPoly_nativeAlias2039
#print axioms qrOriginalOrbitSeed_of_nativeBank2039
end
end RectangularH3.PaperPencil
