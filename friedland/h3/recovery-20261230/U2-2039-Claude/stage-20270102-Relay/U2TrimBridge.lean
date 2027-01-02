import U2TrimProof
namespace RectangularH3.U2Jan.Binary
open Cert Module Matrix
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32000000
noncomputable section
variable {a b c r X Y Z seed : ℕ}

theorem trimmed_grid (hh : 0<r*(a+b+c)) (ok : Trim.test (r*(a+b+c)) (a*(b*c)) seed (Trim.single a b c X Y Z)=true) :
    GridSpan a b c r := by
  let A := jac (point a b c r X Y Z)
  let w := a*(b*c)
  let M := rows a b c r X Y Z
  have inj : Function.Injective Aᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u h
    let f := u ∘ (coord a b c).symm
    have zero (j : ℕ) (hj : j<r*(a+b+c)) : dot f M j=0 := by
      obtain ⟨t,ht⟩ := row_eq X Y Z (⟨j,hj⟩ : Fin (r*(a+b+c)))
      unfold dot
      rw [←(coord a b c).sum_comp]
      refine Eq.trans ?_ (congrFun h t)
      change _ = ∑ i, A i t * u i
      apply Finset.sum_congr rfl
      intro i _
      change bit (rc (a*(b*c)) (rows a b c r X Y Z) j (coord a b c i).val) * f (coord a b c i)=_
      rw [ht i]
      simp [A,f]
    funext i
    simpa [f] using Trim.sound bit f bf bt (fun _ _ hi p h0 => step149 f hi p 0 h0) (Trim.single a b c X Y Z) hh zero ok (coord a b c i)
  apply grid_of_jac (point a b c r X Y Z)
  change _≤A.rank
  rw [← Matrix.rank_transpose]
  change _≤finrank F ↥Aᵀ.mulVecLin.range
  rw [LinearMap.finrank_range_of_inj inj,finrank_pi]
  simp [Rx,Nat.mul_assoc]

#print axioms trimmed_grid
end
end RectangularH3.U2Jan.Binary
namespace RectangularH3.U2Jan.Double
open Binary Cert Module Matrix
noncomputable section
set_option Elab.async false
set_option maxRecDepth 21000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 32000000
variable {a b c r X T Y Z seed n h m j : ℕ}

theorem triangular (f : Fin n → F) (d : Nat → Nat × Nat) (hh : 0<h)
    (zero : ∀ j, j<h → weight f (d j)=0)
    (ok : Trim.test (h+h) (n+n) seed
      (fun k => if k<h then pair n (d k).1 (d k).2 else
        pair n (d (k-h)).2 ((d (k-h)).1 ^^^ (d (k-h)).2)) = true) (i : Fin n) : f i=0 := by
  let v := fun k => if k<h then pair n (d k).1 (d k).2 else
    pair n (d (k-h)).2 ((d (k-h)).1 ^^^ (d (k-h)).2)
  have hz (j : ℕ) (hj : j<h+h) : dot (duplicate f) (pack (n+n) v (h+h)) j = 0 := by
    by_cases lt : j<h
    · rw [dot_pair f (d j).1 (d j).2 v hj (if_pos lt)]
      exact zero j lt
    rw [dot_pair f (d (j-h)).2 ((d (j-h)).1 ^^^ (d (j-h)).2) v hj (if_neg lt),rotated,
      Prod.mk.eta,zero _ (by omega),mul_zero]
  have di := Trim.sound bit (duplicate f) bf bt (fun _ _ hi p h0 => stepE (duplicate f) hi p 0 h0) v (show 0<h+h by omega) hz ok (Fin.castAdd n i)
  simpa only [duplicate,Fin.addCases_left] using di

theorem trimmed_grid (hh : 0<r*(a+b+c)) (ok : Trim.test (r*(a+b+c)+r*(a+b+c)) (a*(b*c)+a*(b*c)) seed (expanded a b c r X T Y Z)=true) :
    GridSpan a b c r := by
  let A := jac (point a b c r X T Y Z)
  let n := a*(b*c)
  let d := line a b c X T Y Z
  have inj : Function.Injective Aᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u h
    let f := u ∘ (coord a b c).symm
    have zero (j : ℕ) (hj : j<r*(a+b+c)) : weight f (d j)=0 := by
      obtain ⟨t,ht⟩ := row_eq X T Y Z (⟨j,hj⟩ : Fin (r*(a+b+c)))
      unfold weight
      rw [←(coord a b c).sum_comp]
      refine Eq.trans ?_ (congrFun h t)
      change _ = ∑ i, A i t * u i
      apply Finset.sum_congr rfl
      intro i _
      change lift (line a b c X T Y Z j) (coord a b c i).val*f (coord a b c i)=_
      rw [ht i]
      simp [A,f]
    funext i
    simpa [f] using triangular f d hh zero (seed:=seed) ok (coord a b c i)
  apply grid_of_jac (point a b c r X T Y Z)
  change _≤A.rank
  rw [← Matrix.rank_transpose]
  change _≤finrank F ↥Aᵀ.mulVecLin.range
  rw [LinearMap.finrank_range_of_inj inj,finrank_pi]
  simp [Rx,Nat.mul_assoc]
#print axioms triangular
#print axioms trimmed_grid
end
end RectangularH3.U2Jan.Double
