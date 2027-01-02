import U2Adjacent
namespace RectangularH3.U2Jan.Interpolate
open Module Submodule Matrix Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c r : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a}
variable {s : Shape H blk nxt A B tag pt p q toG}

def signVec (x y : I) (ne : Bool) : I → ℂ := if ne then negative x y else positive x y
omit [Fintype I] [Fintype H] [DecidableEq H] in
theorem signVan {x y z : I} (i : Bool) (a0 : x≠z) (b0 : y≠z) :
    signVec x y i z=0 := by
  cases i <;> simp [signVec,negative,positive,unit,Ne.symm a0,Ne.symm b0]

/- The same source pair may be used twice with opposite signs. -/
omit [Fintype H] [DecidableEq H] in
theorem signPair {x y : I} (ne : x≠y) (i j : Bool) :
    ∑ k, signVec x y i k * (signVec x y j k / 2) = if i=j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [signVec,negative,positive,unit,Pi.single_apply,add_mul,sub_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,ite_mul,ne,Ne.symm ne] <;> norm_num

omit [Fintype H] [DecidableEq H] in
theorem otherPair {x y u v : I} (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (i j : Bool) :
    ∑ k, signVec x y i k * (signVec u v j k / 2) = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases a0 : x=k
  · subst k;rw [signVan j (Ne.symm xu) (Ne.symm xv),zero_div,mul_zero]
  by_cases b0 : y=k
  · subst k;rw [signVan j (Ne.symm yu) (Ne.symm yv),zero_div,mul_zero]
  rw [signVan i a0 b0,zero_mul]

structure Signed (w : Scheme s) where
  dest : H ↪ I
  link : H → K
  neg : H → Bool
  toBlock : ∀ h, blk (dest h)=w.target h
  mark : ∀ h, w.mark h=signVec (p (link h)) (q (link h)) (neg h)
  unique : ∀ h k, link h=link k → neg h=neg k → h=k
  first : Function.Injective p
  second : Function.Injective q
  free : ∀ h k, p (link h)≠dest k ∧ q (link h)≠dest k

variable {w : Scheme s} (z : Signed w)

def fromSigned : Slots w where
  dest := z.dest
  src h := blk (pt (z.link h))
  dual h i := w.mark h i / 2
  block := z.toBlock
  empty h k := by rw [z.mark h,signVan _ (z.free h k).1 (z.free h k).2]
  zero h k := by rw [z.mark h,signVan _ (z.free h k).1 (z.free h k).2,zero_div]
  support h i he := by
    obtain ⟨hp,_,hq,_⟩ := s.slots (z.link h)
    rw [z.mark h,signVan _ (fun e => he ((congrArg blk e).symm.trans hp)) (fun e => he ((congrArg blk e).symm.trans hq)),zero_div]
  pair h k := by
    have dis (i j : K) : p i ≠ q j := by
      intro eq
      have hp := (s.slots i).2.1
      rw [eq,(s.slots j).2.2.2] at hp
      contradiction
    rw [z.mark h,z.mark k]
    by_cases e : z.link h=z.link k
    · rw [e,signPair (dis _ _)]
      by_cases t : z.neg h=z.neg k
      · rw [if_pos t,if_pos (z.unique h k e t)]
      rw [if_neg t,if_neg (fun x => t (congrArg z.neg x))]
    rw [if_neg (fun x => e (congrArg z.link x))]
    exact otherPair (z.first.ne e) (dis _ _) (Ne.symm (dis _ _)) (z.second.ne e) _ _

theorem signed_grid [Fintype K] {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ha : 0<a) (cnt : Fintype.card I=r)
    (count : ∀ u, b+(both (fromSigned z) u).card ≤ (zone blk nxt u).card)
    (localRank : ∀ g, Physical s E b c g) : GridSpan a b c r :=
  adjacent_grid _ ha cnt count localRank

#print axioms fromSigned
#print axioms signed_grid
end
end RectangularH3.U2Jan.Interpolate
