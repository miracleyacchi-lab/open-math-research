import ResearchVerification.Friedland.SatelliteCrossCertificates
import ResearchVerification.Friedland.SquareH2.CompactElimination1009
import ResearchVerification.Friedland.SquareH2.SatelliteCrossProfiles

/-! Only the seven ordinary cross profiles used by the singleton
square layout. Small explicit factor tuples and fraction-free pivot
traces replace the old dense inverse certificates.
The underlying matrix and FullBasis conclusion are unchanged. -/
namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates

open Matrix SatelliteCrossCertificates
open scoped BigOperators

def columnEquiv (b c r s e : ℕ)
    (hc : r*c+(s*b+e*3)=3*(b*c)) :
    Col b c r s e ≃ Fin (3*(b*c)) :=
  (colCode b c r s e).trans (finCongr hc)

def square {b c r s e : ℕ} (d : Data b c r s e)
    (hc : r*c+(s*b+e*3)=3*(b*c)) :
    Matrix (Fin (3*(b*c))) (Fin (3*(b*c))) ℤ :=
  (matrix d).submatrix (rowCode b c).symm
    (columnEquiv b c r s e hc).symm

/-- Actual square replay gives the original FullBasis proposition,
with no stored inverse or additional geometric assumption. -/
theorem full_of_trace {b c r s e : ℕ} (d : Data b c r s e)
    (hc : r*c+(s*b+e*3)=3*(b*c))
    (tr : List (Fin (3*(b*c)) × Fin (3*(b*c))))
    (h : CompactElimination1009.check
      (CompactElimination1009.ofMatrix (square d hc)) tr=true) :
    FullBasis d := by
  classical
  have hu := CompactElimination1009.complex_unit (square d hc) tr h
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  let re := rowCode b c
  let ce := columnEquiv b c r s e hc
  let M := (matrix d).map (Int.castRingHom ℂ)
  have hS : Function.Surjective M.mulVec := by
    intro T
    obtain ⟨w,hw⟩ := hs (T ∘ re.symm)
    refine ⟨fun j => w (ce j),?_⟩
    funext i
    have H := congrFun hw (re i)
    change (∑ j : Fin (3*(b*c)),
      (matrix d (re.symm (re i)) (ce.symm j) : ℂ)*w j)=T (re.symm (re i)) at H
    simp only [Equiv.symm_apply_apply] at H
    change (∑ j : Col b c r s e,(matrix d i j : ℂ)*w (ce j))=T i
    rw [← ce.symm.sum_comp (fun j => (matrix d i j : ℂ)*w (ce j))]
    simpa only [Equiv.apply_symm_apply] using H
  have hd : Module.finrank ℂ (Col b c r s e → ℂ)=
      Module.finrank ℂ (Row b c → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin]
    exact hc
  have hi : Function.Injective M.mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f:=M.mulVecLin)).mpr hS
  exact ⟨hS,Matrix.mulVec_injective_iff.mp hi⟩

def data0 : Data 2 2 3 3 0 :=
  ⟨#[1,0,0,0,1,0,0,0,1],
    #[1,0,1,1,1,2],
    #[1,1,0,0,1,1,1,0,1],
    #[1,0,1,1,1,2],
    #[],
    #[]⟩

def trace0 : List (Fin 12 × Fin 12) :=
  [(0,0),(1,1),(2,4),(3,5),(4,8),(5,9),(6,6),(7,8),(8,8),(9,10),(10,11),(11,11)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile0 : respects 1 1 data0 ∧ FullBasis data0 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data0 (by decide) trace0 ?_⟩
  decide +kernel

def data1 : Data 2 3 3 3 1 :=
  ⟨#[1,0,0,0,1,0,0,0,1],
    #[1,0,1,1,1,2],
    #[1,1,1,4,2,1,9,3,1],
    #[1,0,0,0,1,0,0,0,1],
    #[0,1],
    #[1,1,1]⟩

def trace1 : List (Fin 18 × Fin 18) :=
  [(0,0),(1,1),(2,2),(3,6),(4,7),(5,8),(6,12),(7,13),(8,14),(9,9),(10,12),(11,12),(12,13),(13,13),(14,14),(15,15),(16,16),(17,17)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile1 : respects 1 0 data1 ∧ FullBasis data1 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data1 (by decide) trace1 ?_⟩
  decide +kernel

def data2 : Data 4 3 6 3 2 :=
  ⟨#[1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,1,0,0,1,2,0,0,0,0,1,0,0,0,1,1,0,0,1,2],
    #[1,1,1,4,2,1,9,3,1],
    #[1,0,0,0,1,0,0,0,1],
    #[0,1,0,0,0,0,0,1],
    #[1,1,1,1,1,1]⟩

def trace2 : List (Fin 36 × Fin 36) :=
  [(0,0),(1,1),(2,2),(3,12),(4,13),(5,14),(6,24),(7,25),(8,26),(9,24),(10,25),(11,26),(12,18),(13,19),(14,20),(15,30),(16,31),(17,32),(18,27),(19,27),(20,21),(21,24),(22,28),(23,27),(24,28),(25,25),(26,29),(27,28),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile2 : respects 1 0 data2 ∧ FullBasis data2 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data2 (by decide) trace2 ?_⟩
  decide +kernel

def data3 : Data 6 3 9 3 3 :=
  ⟨#[1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,0,0,1,1,0,0,0,0,1,2,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,1,2,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,1,2],
    #[1,1,1,4,2,1,9,3,1],
    #[1,0,0,0,1,0,0,0,1],
    #[0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1],
    #[1,1,1,1,1,1,1,1,1]⟩

def trace3 : List (Fin 54 × Fin 54) :=
  [(0,0),(1,1),(2,2),(3,18),(4,19),(5,20),(6,36),(7,37),(8,38),(9,36),(10,37),(11,38),(12,24),(13,25),(14,26),(15,42),(16,43),(17,44),(18,24),(19,25),(20,26),(21,30),(22,31),(23,32),(24,48),(25,49),(26,50),(27,30),(28,39),(29,30),(30,36),(31,33),(32,42),(33,33),(34,40),(35,39),(36,37),(37,40),(38,43),(39,41),(40,42),(41,42),(42,43),(43,43),(44,44),(45,48),(46,49),(47,50),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile3 : respects 1 0 data3 ∧ FullBasis data3 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data3 (by decide) trace3 ?_⟩
  decide +kernel

def data4 : Data 3 3 3 3 3 :=
  ⟨#[1,1,1,1,2,4,1,3,9],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,1,1,1,0,1],
    #[1,1,1,1,4,16,1,9,81]⟩

def trace4 : List (Fin 27 × Fin 27) :=
  [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,12),(11,15),(12,12),(13,13),(14,16),(15,20),(16,23),(17,26),(18,19),(19,19),(20,21),(21,22),(22,23),(23,24),(24,24),(25,25),(26,26)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile4 : respects 0 0 data4 ∧ FullBasis data4 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data4 (by decide) trace4 ?_⟩
  decide +kernel

def data5 : Data 4 3 4 3 4 :=
  ⟨#[1,1,1,1,2,4,1,3,9,1,4,16],
    #[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,0,1,1,0,0,0,1,1,1,0,0,1],
    #[1,1,1,1,4,16,1,9,81,1,16,256]⟩

def trace5 : List (Fin 36 × Fin 36) :=
  [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,15),(14,18),(15,21),(16,21),(17,21),(18,19),(19,22),(20,26),(21,29),(22,32),(23,35),(24,25),(25,25),(26,27),(27,27),(28,28),(29,29),(30,30),(31,31),(32,33),(33,33),(34,34),(35,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile5 : respects 0 0 data5 ∧ FullBasis data5 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data5 (by decide) trace5 ?_⟩
  decide +kernel

def data6 : Data 5 3 5 3 5 :=
  ⟨#[1,1,1,1,2,4,1,3,9,1,4,16,1,5,25],
    #[1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,1,0,0,0,1],
    #[1,1,1,1,4,16,1,9,81,1,16,256,1,25,625]⟩

def trace6 : List (Fin 45 × Fin 45) :=
  [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,18),(17,21),(18,24),(19,27),(20,24),(21,27),(22,22),(23,25),(24,28),(25,32),(26,35),(27,38),(28,41),(29,44),(30,31),(31,31),(32,33),(33,33),(34,34),(35,36),(36,36),(37,37),(38,39),(39,40),(40,41),(41,42),(42,42),(43,43),(44,44)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile6 : respects 0 0 data6 ∧ FullBasis data6 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data6 (by decide) trace6 ?_⟩
  decide +kernel

open SatelliteCrossLibrary (profile)

theorem singleton_verified (i : Fin 7) :
    ∃ d : Data (profile (Fin.castLE (by decide : 7≤22) i)).b
      (profile (Fin.castLE (by decide : 7≤22) i)).c
      (profile (Fin.castLE (by decide : 7≤22) i)).r
      (profile (Fin.castLE (by decide : 7≤22) i)).s
      (profile (Fin.castLE (by decide : 7≤22) i)).e,
      respects (profile (Fin.castLE (by decide : 7≤22) i)).kr
        (profile (Fin.castLE (by decide : 7≤22) i)).ks d ∧ FullBasis d := by
  fin_cases i
  · exact ⟨data0,tile0⟩
  · exact ⟨data1,tile1⟩
  · exact ⟨data2,tile2⟩
  · exact ⟨data3,tile3⟩
  · exact ⟨data4,tile4⟩
  · exact ⟨data5,tile5⟩
  · exact ⟨data6,tile6⟩

#print axioms full_of_trace
#print axioms singleton_verified
end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
