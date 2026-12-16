import PairJet30

/-! Recover every derivative at a partner from a single substituted test.
A single nonzero moment at the repeated index suffices. No independent
genericity assumptions on the divided rows or on their projections. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided Bins
open scoped BigOperators

variable {I P A C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
variable (x q : I → A) (y : I → P → ℂ) (z : I → C)
    (F G : Form A P C) (a b u v : A) (t : I → ℂ) (p r : ℕ)

def signal (i j : I) : ℂ :=
    diff p (t j) (t i) * F u (y j) (z i) + diff r (t j) (t i) * F v (y j) (z i)

theorem honest (h : Compatible x q y z F G) (hf : Annihilates F x y z) (i j : I)
    (hij : t j≠t i ∨ j=i)
    (hi : x i=a+t i • b) (hj : x j=a+t j • b)
    (qi : q i=(t i)^p • u+(t i)^r • v) (qj : q j=(t j)^p • u+(t j)^r • v) :
    signal y z F u v t p r i j=G b (y j) (z i) := by
  rcases hij with hn|rfl
  · rw [signal,diff_eq _ _ _ hn,diff_eq _ _ _ hn,
      ← secant x q y z h i j a b t hi hj hn,qi,qj]
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
    ring
  · rw [signal,hf.armA,hf.armA,h.armA]
    ring

variable {J : Type*} [Fintype J] (ι : J → I)

theorem moment (i : I) (w : J → ℂ) (hw : ∑ j,w j • y (ι j)=0) :
    ∑ j,w j * G b (y (ι j)) (z i)=0 := by
  have he := congrArg (fun m => G b m (z i)) hw
  simpa only [map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    map_zero,LinearMap.zero_apply] using he

theorem recover (i : I) (s : J) (w : J → ℂ) (hw : ∑ j,w j • y (ι j)=0)
    (hn : w s ≠ 0)
    (hs : ∑ j,w j * signal y z F u v t p r i (ι j)=0)
    (off : ∀ j, j≠s → signal y z F u v t p r i (ι j)=G b (y (ι j)) (z i)) :
    ∀ j, signal y z F u v t p r i (ι j)=G b (y (ι j)) (z i) := by
  classical
  intro j
  by_cases h : j=s
  · subst j
    have hz := sub_eq_zero.mpr (hs.trans (moment y z G b ι i w hw).symm)
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single s] at hz
    · rw [←mul_sub] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    · intro j _ hj
      rw [off j hj,sub_self]
    · simp
  · exact off j h

theorem partner (h : Compatible x q y z F G) (hf : Annihilates F x y z)
    (i : I) (s : J) (hw : Function.Injective (t ∘ ι)) (ht : t (ι s)=t i)
    (hi : x i=a+t i • b) (hj : ∀ j,x (ι j)=a+t (ι j) • b)
    (qi : q i=(t i)^p • u+(t i)^r • v) (qj : ∀ j,q (ι j)=t (ι j)^p • u+t (ι j)^r • v)
    (w₀ : J → ℂ) (h0 : ∑ j,w₀ j • y (ι j)=0) (hn : w₀ s≠0)
    (hrow : ∑ j,w₀ j * signal y z F u v t p r i (ι j)=0) :
    ∀ w : J → ℂ, (∑ j,w j • y (ι j)=0) →
      ∑ j,w j * signal y z F u v t p r i (ι j)=0 := by
  have he := recover y z F G b u v t p r ι i s w₀ h0 hn hrow
    (fun j hjs => honest x q y z F G a b u v t p r h hf i (ι j)
      (Or.inl (fun eq => hjs (hw (eq.trans ht.symm)))) hi (hj j) qi (qj j))
  intro w hw'
  simp only [he]
  exact moment y z G b ι i w hw'

#print axioms honest
#print axioms moment
#print axioms recover
#print axioms partner
end
end RectangularH3.Four.Jet
