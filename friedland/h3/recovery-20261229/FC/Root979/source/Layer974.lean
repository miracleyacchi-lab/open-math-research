import Upper957
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
theorem layer974 {E R I L J:Type} [Fintype E] [Fintype R] [Fintype L] [Fintype J]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ) (s:ℕ→I) (hs:Set.InjOn s (Set.Iio 10))
    (old:Basis J ℂ (range R0.mulVecLin)) (o:J→I)
    (ho:∀j,(old j).val∈range (T (o j)).mulVecLin) (exclude:∀j,∀k<10,o j≠s k) :
    let S:=range R0.mulVecLin
    let Z:=ker R0ᵀ.mulVecLin
    let C (i:I):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
    let Φ:=paperOwnerEvalSpan2135 R0 T
    let V:=paperFlagSpace0031 C s
    let A (j:ℕ):=finrank ℂ (V j)-finrank ℂ (V (j+1))
    let H (j:ℕ):=finrank ℂ (⨆k:Fin j,S⊓range (T (s k.val)).mulVecLin : Submodule ℂ (E→ℂ))
    let P (j:ℕ):=finrank ℂ (Φ⊓paperPhiFlagP60 R0 (V j) : Submodule ℂ _)
    (∀n≤10,∀u v:Fin n↪I,finrank ℂ (⊤⊓⨅k,C (u k) : Submodule ℂ Z)=finrank ℂ (⊤⊓⨅k,C (v k) : Submodule ℂ Z)) →
    (∀j<9,A (j+1)≤A j) →
    ∀ j,j<9→A (j+1)*finrank ℂ S + (A j-A (j+1))*H j+P (j+1)≤P j := by
  classical
  intro S Z C Φ V A H P uni dec j hj
  let pref:=paperFlagPrefix0031 s hs (show j≤10 by omega)
  have na:s j∉Set.range pref:=paper_flag_not_previous0031 s hs le_rfl (by omega)
  have nb:s (j+1)∉Set.range pref:=paper_flag_not_previous0031 s hs (by omega) (by omega)
  have ne:s (j+1)≠s j:=fun eq=>Nat.succ_ne_self j
    (hs (show j+1<10 by omega) (show j<10 by omega) eq)
  have oldn (u:J):o u∉Set.range pref:=by
    rintro ⟨k,e⟩
    exact exclude u k.val (by omega) e.symm
  have row:=paper_actual_layer_49_p60 R0 T pref (s j) (s (j+1)) na nb ne old o ho oldn
    (fun k=>exclude k j (by omega)) (uni (j+1) (by omega)) (uni (j+2) (by omega))
  have eq (k:ℕ):V k⊓C (s k)=V (k+1):=(paper_flag_space_succ0031 C s k).symm
  change H j * (finrank ℂ (V j) - finrank ℂ (V j ⊓ C (s j) : Submodule ℂ Z))+
    (finrank ℂ S-H j)*(finrank ℂ (V j ⊓ C (s j) : Submodule ℂ Z)-
     finrank ℂ (V j ⊓ C (s j) ⊓ C (s (j+1)) : Submodule ℂ Z))+
    finrank ℂ (Φ⊓paperPhiFlagP60 R0 (V j⊓C (s j)) : Submodule ℂ _)≤P j at row
  rw [eq j,eq (j+1)] at row
  change H j*A j+(finrank ℂ S-H j)*A (j+1)+P (j+1)≤P j at row
  have ht:H j≤finrank ℂ S:=Submodule.finrank_mono (iSup_le fun _=>inf_le_left)
  have le:=dec j hj
  zify [ht,le] at row ⊢
  linarith only [row]
#print axioms layer974
end
end RectangularH3.PaperPencil
