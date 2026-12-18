import ElevenEvaluatedKernel

namespace RectangularH3.ElevenCore

def blockWidth (a : Fin 5) : ℕ := ([1,3,2,3,1] : List ℕ)[a.val]!
def blockHeight (a : Fin 5) : ℕ := ([3,10,7,11,4] : List ℕ)[a.val]!

theorem orderedCondition_kernel {I : Type*} [DecidableEq I]
    (s t : I) (a b : Fin 5) (x : ProductVariable I → ℂ)
    (hd : MvPolynomial.eval x (orderedCondition s t a b) ≠ 0)
    (z : Unknown (blockWidth a) (blockHeight a) (blockWidth b) → ℂ)
    (hz : ((parametricRows s t (blockWidth a) (blockHeight a)
      (blockWidth b) (blockHeight b)).map (MvPolynomial.eval x)).mulVec z = 0) :
    z = 0 := by
  fin_cases a <;> fin_cases b <;> by_cases he : s = t <;>
    simp [orderedCondition, he, blockWidth, blockHeight] at hd hz ⊢ <;>
    first
    | exact evaluated_ordered_kernel_zero s t 1 3 1 3 40 pick0 columnEquiv0 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 1 3 1 3 40 pick1 columnEquiv1 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 1 3 3 10 120 pick2 columnEquiv2 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 10 1 3 112 pick3 columnEquiv3 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 10 3 10 336 pick4 columnEquiv4 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 10 3 10 336 pick5 columnEquiv5 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 10 2 7 224 pick6 columnEquiv6 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 2 7 3 10 216 pick7 columnEquiv7 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 2 7 2 7 144 pick8 columnEquiv8 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 2 7 2 7 144 pick9 columnEquiv9 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 2 7 3 11 216 pick10 columnEquiv10 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 11 2 7 208 pick11 columnEquiv11 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 11 3 11 312 pick12 columnEquiv12 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 11 3 11 312 pick13 columnEquiv13 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 3 11 1 4 104 pick14 columnEquiv14 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 1 4 3 11 96 pick15 columnEquiv15 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 1 4 1 4 32 pick16 columnEquiv16 x hd z hz
    | exact evaluated_ordered_kernel_zero s t 1 4 1 4 32 pick17 columnEquiv17 x hd z hz

theorem radialCondition_kernel {I : Type*}
    (s : I) (a : Fin 5) (i : Fin 6) (x : ProductVariable I → ℂ)
    (hd : MvPolynomial.eval x (radialCondition s a i) ≠ 0)
    (z : (Fin (8*blockWidth a-blockHeight a) ⊕ Fin (blockWidth a)) → ℂ)
    (hz : ((parametricRadial s (blockWidth a) (blockHeight a)
      ⟨i.val, by omega⟩).map (MvPolynomial.eval x)).transpose.mulVec z = 0) :
    z = 0 := by
  fin_cases a <;> fin_cases i <;>
    simp [radialCondition, blockWidth, blockHeight] at hd hz ⊢ <;>
    first
    | exact evaluated_radial_kernel_zero s 1 3 (0 : Fin 8) radialCert0 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 3 (1 : Fin 8) radialCert1 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 3 (2 : Fin 8) radialCert2 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 3 (3 : Fin 8) radialCert3 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 3 (4 : Fin 8) radialCert4 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 3 (5 : Fin 8) radialCert5 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (0 : Fin 8) radialCert12 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (1 : Fin 8) radialCert13 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (2 : Fin 8) radialCert14 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (3 : Fin 8) radialCert15 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (4 : Fin 8) radialCert16 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 10 (5 : Fin 8) radialCert17 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (0 : Fin 8) radialCert24 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (1 : Fin 8) radialCert25 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (2 : Fin 8) radialCert26 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (3 : Fin 8) radialCert27 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (4 : Fin 8) radialCert28 x hd z hz
    | exact evaluated_radial_kernel_zero s 2 7 (5 : Fin 8) radialCert29 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (0 : Fin 8) radialCert36 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (1 : Fin 8) radialCert37 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (2 : Fin 8) radialCert38 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (3 : Fin 8) radialCert39 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (4 : Fin 8) radialCert40 x hd z hz
    | exact evaluated_radial_kernel_zero s 3 11 (5 : Fin 8) radialCert41 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (0 : Fin 8) radialCert48 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (1 : Fin 8) radialCert49 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (2 : Fin 8) radialCert50 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (3 : Fin 8) radialCert51 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (4 : Fin 8) radialCert52 x hd z hz
    | exact evaluated_radial_kernel_zero s 1 4 (5 : Fin 8) radialCert53 x hd z hz

theorem adjacent_assembly_kernels {I : Type*} [Fintype I] [DecidableEq I]
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s t (z : Unknown (blockWidth (typ s)) (blockHeight (typ s))
        (blockWidth (typ t)) → ℂ),
        ((parametricRows s t (blockWidth (typ s)) (blockHeight (typ s))
          (blockWidth (typ t)) (blockHeight (typ t))).map
          (MvPolynomial.eval x)).mulVec z = 0 → z = 0) ∧
      (∀ s (i : Fin 6)
        (z : (Fin (8*blockWidth (typ s)-blockHeight (typ s)) ⊕
          Fin (blockWidth (typ s))) → ℂ),
        ((parametricRadial s (blockWidth (typ s)) (blockHeight (typ s))
          ⟨i.val, by omega⟩).map (MvPolynomial.eval x)).transpose.mulVec z = 0 →
        z = 0) := by
  obtain ⟨x,ho,hr⟩ := adjacent_assembly_witness typ q ht
  refine ⟨x, ?_, ?_⟩
  · intro s t z hz
    exact orderedCondition_kernel s t (typ s) (typ t) x (ho s t) z hz
  · intro s i z hz
    exact radialCondition_kernel s (typ s) i x (hr s i) z hz

#print axioms adjacent_assembly_kernels

end RectangularH3.ElevenCore
