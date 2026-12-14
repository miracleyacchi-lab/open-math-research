import AntiCorrect
/-! The secondary equation arrays of §4. Long rows are returned in
their original coordinates via E. No independent variation of individual
anti-diagonals is assumed. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 2500000
variable {n N F H k w d : ℕ}

def repack (n : ℕ) (E : BasisMap F k H) : (Table n F × Table n k) →ₗ[ℂ] Table n H where
  toFun v ij := E (atRow v.1 ij.1,atRow v.2 ij.1) ij.2
  map_add' x y := by
    funext ij
    exact congrFun (E.map_add (atRow x.1 ij.1,atRow x.2 ij.1)
      (atRow y.1 ij.1,atRow y.2 ij.1)) ij.2
  map_smul' a x := by
    funext ij
    exact congrFun (E.map_smul a (atRow x.1 ij.1,atRow x.2 ij.1)) ij.2

theorem pack_inj (E : BasisMap F k H) : Function.Injective (repack n E) := by
  intro x y h
  have he (i : Fin n) : (atRow x.1 i,atRow x.2 i)=(atRow y.1 i,atRow y.2 i) :=
    E.injective (funext fun j => congrFun h (i,j))
  apply Prod.ext
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.fst (he i)) j
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.snd (he i)) j

abbrev Primary (n H k w F : ℕ) := Table (2*w) H × Table n F × Table n k

def unstack (low : Bool) (p : Params n N F H) (E : BasisMap F k H) (w : ℕ) :
    Primary n H k w F →ₗ[ℂ] (Table (2*w) H × Table n H) :=
  LinearMap.prodMap (LinearMap.id + shear w low p E) (repack n E)

theorem unstack_inj (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (unstack low p E w) := by
  intro x y h
  apply Prod.ext
  · have hu : x.1+shear w low p E x.1=y.1+shear w low p E y.1 := congrArg Prod.fst h
    simpa only [correction] using congrArg (correct w low p E) hu
  · exact pack_inj E (congrArg Prod.snd h)

def variation (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) :
    Source n H k →ₗ[ℂ] Primary n H k w F :=
  ((correct w low p E).comp (shortPath low t p E M D 1-shortPath low t p E M D 0)).prod 0

def arrayMap (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) :=
  let U := stacked p M (bottom p E)
  let V := variation low t p E M D
  ((unstack low p E w).comp (U + ε • V)).prod (ε • middleRow k H D)

variable (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F (H+1))
    (E : BasisMap F k (H+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ)
include ht

theorem actual_short (ε : ℂ) (x : Source n (H+1) k) :
    (arrayMap low t p E M D ε x).1.1 = shortPath low t p E M D ε x := by
  apply no_loss low p E
  let y := (stacked p M (bottom p E) + ε • variation low t p E M D) x
  change correct w low p E (y.1+shear w low p E y.1) = _
  rw [correction,short_normal low t ht]
  rfl

theorem actual_long (he : ∀ z, leading p *ᵥ E z=z.1)
    (ε : ℂ) (x : Source n (H+1) k) (i : Fin n) :
    atRow (arrayMap low t p E M D ε x).1.2 i = longPath low t p E x i := by
  have heq : ((stacked p M (bottom p E) + ε • variation low t p E M D) x).2 =
      (stacked p M (bottom p E) x).2 := by
    simp [variation]
  change atRow (repack n E (((stacked p M (bottom p E) + ε • variation low t p E M D) x).2)) i = _
  rw [heq]
  apply E.symm.injective
  rw [long_path low t ht p E he]
  exact E.symm_apply_apply (atRow ((longRows p).mulVecLin x.1) i, atRow (bottom p E x.1+x.2) i)

theorem actual_middle (ε : ℂ) (x : Source n (H+1) k) (r : Fin d) (a b : Fin n → ℂ) :
    (arrayMap low t p E M D ε x).2 r =
      ∑ i, anti t (pulse t (x.1 (i,Fin.last H))) (tailV t (a i) (b i) (D r i) ε) := by
  change ε * (∑ i, D r i * x.1 (i,Fin.last H)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(high_coefficients t ht 0 0 0 0 (a i) (b i) (D r i) ε (x.1 (i,Fin.last H))).2.2.2,
      mul_comm (D r i)]

omit ht in
theorem array_rank (ε : ℂ) :
    finrank ℂ (range (arrayMap low t p E M D ε)) =
    finrank ℂ (range ((stacked p M (bottom p E) + ε • variation low t p E M D).prod
      (ε • middleRow k H D))) := by
  let U := stacked p M (bottom p E) + ε • variation low t p E M D
  let V := ε • middleRow k H D
  have hk : ker (arrayMap low t p E M D ε) = ker (U.prod V) := by
    change ker (((unstack low p E w).comp U).prod V) = _
    rw [ker_prod,ker_prod,ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (unstack_inj low p E))]
  have h := finrank_range_add_finrank_ker (arrayMap low t p E M D ε)
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (finrank_range_add_finrank_ker (U.prod V)).symm)
#print axioms actual_short
#print axioms actual_long
#print axioms actual_middle
#print axioms array_rank
end
end ResearchVerification.Friedland.RectH2.Chain
