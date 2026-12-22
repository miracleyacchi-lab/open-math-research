import X2ActualFullFreeOrbit0134

namespace RectangularH3.X2
open RectangularH3.X1
open scoped BigOperators

variable {K I I' J : Type*} [Field K]

/-- Apply the changed first-factor quotient coordinates in each fixed
third-coordinate slice. The original mark types are untouched. -/
def x2YRows2033 (P : (I → K) →ₗ[K] (I' → K)) :
    (I × J → K) →ₗ[K] (I' × J → K) where
  toFun x r := P (fun a => x (a,r.2)) r.1
  map_add' x y := by
    funext r
    exact congrFun (P.map_add (fun a => x (a,r.2)) (fun a => y (a,r.2))) r.1
  map_smul' c x := by
    funext r
    exact congrFun (P.map_smul c (fun a => x (a,r.2))) r.1

theorem x2_y_rows_inj2033 (P : (I → K) →ₗ[K] (I' → K))
    (hP : Function.Injective P) : Function.Injective (x2YRows2033 (J:=J) P) := by
  intro x y he
  funext r
  have hc : P (fun a => x (a,r.2)) = P (fun a => y (a,r.2)) := by
    funext p
    exact congrFun he (p,r.2)
  exact congrFun (hP hc) r.1

variable {B E : Type*} [Fintype B]

omit [Fintype B] in
theorem x2_ordinary_y_rows2033 (D : LiteralDonor0134 K B E I J)
    (P : (I → K) →ₗ[K] (I' → K)) (l : B ⊕ E) :
    x2YRows2033 P (ordinary0134 D l) = ordinary0134 (D.project P LinearMap.id) l := by
  funext r
  change P (fun a => D.y l a * D.z l r.2) r.1 = P (D.y l) r.1 * D.z l r.2
  have he : (fun a => D.y l a * D.z l r.2) = D.z l r.2 • D.y l := by
    funext a
    exact mul_comm _ _
  rw [he,map_smul]
  exact mul_comm _ _

theorem x2_primary_y_rows2033 (D : LiteralDonor0134 K B E I J)
    (P : (I → K) →ₗ[K] (I' → K)) (l : B ⊕ E) (w : B → K) :
    x2YRows2033 P (primaryDifference0134 D l w) =
      primaryDifference0134 (D.project P LinearMap.id) l w := by
  let c (n : B) := w n * ((D.speed (.inl n) - D.speed l) / (D.slope (.inl n) - D.slope l))
  let L : I → K := ∑ n, c n • D.y (.inl n)
  have hm : P L = ∑ n, c n • P (D.y (.inl n)) := by
    simp only [L,map_sum,map_smul]
  funext r
  change P (fun a => (∑ n, c n * D.y (.inl n) a) * D.z l r.2) r.1 =
      (∑ n, c n * P (D.y (.inl n)) r.1) * D.z l r.2
  have he : (fun a => (∑ n, c n * D.y (.inl n) a) * D.z l r.2) =
      D.z l r.2 • L := by
    funext a
    simp only [L,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_comm (D.z l r.2)]
  rw [he,map_smul,hm]
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_comm (D.z l r.2)]


theorem x2_secondary_y_rows2033 (D : LiteralDonor0134 K B E I J)
    (P : (I → K) →ₗ[K] (I' → K)) (s : K) (l : E) (w : B → K) :
    x2YRows2033 P (secondaryDifference0134 D s l w) =
      secondaryDifference0134 (D.project P LinearMap.id) s l w := by
  let c (n : B) := w n * slopeDiagonal0113 (fun k => D.slope (.inl k)) s n
  let L : I → K := ∑ n, c n • D.y (.inl n)
  have hm : P L = ∑ n, c n • P (D.y (.inl n)) := by
    simp only [L,map_sum,map_smul]
  funext r
  change P (fun a => -(∑ n, c n * D.y (.inl n) a) * D.z (.inr l) r.2) r.1 =
      -(∑ n, c n * P (D.y (.inl n)) r.1) * D.z (.inr l) r.2
  have he : (fun a => -(∑ n, c n * D.y (.inl n) a) * D.z (.inr l) r.2) =
      D.z (.inr l) r.2 • -L := by
    funext a
    simp only [L,Pi.smul_apply,Finset.sum_apply,Pi.neg_apply,smul_eq_mul,mul_comm (D.z (.inr l) r.2)]
  rw [he,map_smul,map_neg,hm]
  simp only [Pi.smul_apply,Finset.sum_apply,Pi.neg_apply,smul_eq_mul,mul_comm (D.z (.inr l) r.2)]

#print axioms x2_y_rows_inj2033
#print axioms x2_ordinary_y_rows2033
#print axioms x2_primary_y_rows2033
#print axioms x2_secondary_y_rows2033
end RectangularH3.X2
