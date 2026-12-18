import ElevenRankCertificate

namespace RectangularH3.ElevenCore

theorem kernel_zero_of_selected_minor
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {K : Type*} [Field K]
    (A : Matrix κ ι K) (pick : ι → κ)
    (C : Matrix ι ι K)
    (h : C * (fun i j => A (pick i) j : Matrix ι ι K) = 1)
    (z : ι → K) (hz : A.mulVec z = 0) : z = 0 := by
  apply kernel_zero_of_left_inverse _ C h z
  funext i
  exact congrFun hz (pick i)

#print axioms kernel_zero_of_selected_minor

end RectangularH3.ElevenCore
