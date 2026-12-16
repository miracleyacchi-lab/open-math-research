import KitChord57

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open scoped BigOperators
variable {m h l c r : ℕ}
theorem lift_selection (S : Finset (Fin h)) (z : Team m l) (Z : Team h l)
    (e : Fin r ⊕ Fin l ≃ Fin c) (hz : Function.Surjective (synth z)) :
    ∃ α : Team h m,shifted S α (fun j => push e (z j)) (fun i => push e (Z i)) 0=
      (fun i => push e (Z i)) := by
  choose α hα using fun i => hz (Z i)
  refine ⟨α,?_⟩
  funext i
  by_cases hi : i∈S
  · simp only [shifted,if_pos hi,zero_smul,add_zero]
    funext x
    obtain ⟨p|p,rfl⟩ := e.surjective x
    · simp [push,Finset.sum_apply]
    simpa [push,synth,Finset.sum_apply] using congrFun (hα i) p
  simp [shifted,hi]


#print axioms lift_selection
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57

/-! Coordinate lifts for the three actual zero-amplitude tests. The H
test is required at one; H and B at zero would not furnish independent
labels on the H quotient. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
variable {b c m n h l s t : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l)
abbrev Trip (m n h d : ℕ) := Team m d × Team n d × Team h d
abbrev Coeff (q : Scheme m n h) (l : ℕ) := Team h m × Chord q.T l
variable (p : Coeff q l) (y : Trip m n h b) (Z : Trip m n h c)

def sendB (v : ℂ) := shifted q.T (bridge q.S q.T ρ p.2) Z.2.2 Z.2.1 v
def sendH (u : ℂ) := shifted q.S p.1 Z.1 Z.2.2 u

def LowA (v : ℂ) : Prop :=
  Law q.tA (muted q.tH q.k q.S) q.T (pulses q.tB) y.2.2 y.1 y.2.1
    Z.2.2 Z.1 (sendB q ρ p Z v)
def LowB (u v : ℂ) : Prop :=
  Law q.tB (cuts q.tA q.a) q.S (pulses q.tH) y.1 y.2.1 y.2.2
    Z.1 (sendB q ρ p Z v) (sendH q p Z u)
def High (u : ℂ) : Prop :=
  Law q.tH (muted q.tB q.b q.T) ∅ 0 y.2.1 y.2.2 y.1
    Z.2.1 (sendH q p Z u) Z.1

section
variable {j : ℕ} {q : Scheme m n (m+1)} (R : Raw q b l j s t)
    (e : Fin m ⊕ Fin l ≃ Fin c) (i : Fin l ↪ Fin n)
    (d : Fin n ⊕ Fin j ≃ Fin c) (iB : Fin j ↪ Fin m) (hj : l≤j+1)
    (ρ : Sender q.S q.T j)
include R
omit R in
theorem enlarge {p a r : ℕ} (i : Fin a ↪ Fin p) (z : Team p r)
    (hz : Function.Surjective (synth (z ∘ i))) : Function.Surjective (synth z) := by
  intro v
  obtain ⟨a,ha⟩ := hz v
  refine ⟨Function.extend i a 0,?_⟩
  rw [←ha]
  change (∑ j,Function.extend i a 0 j • z j)=∑ k,a k • z (i k)
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image i)) (by
    intro j _ hj
    have hne : ¬∃ k,i k=j := by
      simpa using hj
    rw [Function.extend_apply' _ _ _ hne,Pi.zero_apply,zero_smul])]
  rw [Finset.sum_image i.injective.injOn]
  exact Finset.sum_congr rfl fun j _ => by rw [i.injective.extend_apply]

include e i hj in
theorem raise_A : ∃ (p : Coeff q j) (y : Trip m n (m+1) b) (Z : Trip m n (m+1) c),
    LowA q ρ p y Z 0 := by
  obtain ⟨x,X,B,z,Z,h,hz,_⟩ :=
    vectors _ _ _ _ R.atA ((Fin.castLEEmb hj).trans (other q.S q.T ρ)) i
  have hz₁ := enlarge (Fin.castLEEmb hj) (z ∘ other q.S q.T ρ) hz
  obtain ⟨β,hβ⟩ := left q.S q.T ρ e z Z hz₁
  refine ⟨(0,β),(X,B,x),
    (fun j => axis (e (.inl j)),fun j => push e (Z j),fun j => push e (z j)),?_⟩
  change Law _ _ _ _ _ _ _ _ _
    (shifted q.T (bridge q.S q.T ρ β) (fun j => push e (z j)) (fun j => push e (Z j)) 0)
  rw [hβ]
  exact expand _ _ _ _ _ _ _ _ _ e h

include d iB in
theorem raise_B : ∃ (p : Coeff q j) (y : Trip m n (m+1) b) (Z : Trip m n (m+1) c),
    LowB q ρ p y Z 0 0 := by
  obtain ⟨x,X,B,z,Z,h,hz,hZ⟩ := vectors _ _ _ _ R.atB iB (first q.S q.T ρ)
  obtain ⟨β,hβ⟩ := right q.S q.T ρ Z d hZ
  have hz' := enlarge iB z hz
  obtain ⟨α,hα⟩ := lift_selection q.S z Z d hz'
  have hshift : shifted q.S α (fun j => push d (z j)) (reserve q.S q.T ρ d Z) 0=
      reserve q.S q.T ρ d Z := by
    funext j
    by_cases hj : j∈q.S
    · have hr : ¬∃ k,rest q.S q.T ρ k=j := by
        rintro ⟨k,rfl⟩
        exact (ρ.1 (.inr k)).property hj
      have hv := congrFun hα j
      simpa [reserve,shifted,hj,Function.extend_apply' _ _ _ hr] using hv
    simp [shifted,hj]
  refine ⟨(α,β),(x,X,B),
    (fun j => push d (z j),fun j => axis (d (.inl j)),reserve q.S q.T ρ d Z),?_⟩
  change Law _ _ _ _ _ _ _ _
    (shifted q.T (bridge q.S q.T ρ β) (reserve q.S q.T ρ d Z) (fun j => axis (d (.inl j))) 0)
    (shifted q.S α (fun j => push d (z j)) (reserve q.S q.T ρ d Z) 0)
  rw [hβ,hshift]
  exact extra (expand _ _ _ _ _ _ _ _ _ d h) (reserve_eq q.S q.T ρ d Z)

theorem raise_H (he : c=m+1+(l-1)) :
    ∃ (p : Coeff q j) (y : Trip m n (m+1) b) (Z : Trip m n (m+1) c),High q p y Z 1 := by
  obtain ⟨x,X,B,z,Z,h⟩ := R.atH
  let d : Fin (m+1) ⊕ Fin (l-1) ≃ Fin c := Fintype.equivOfCardEq (by simp [he])
  let W := fun j => axis (d (.inl j))
  refine ⟨(0,0),(B,x,X),(fun j => push d (Z j),fun j => push d (z j),W),?_⟩
  have hw : shifted q.S (0 : Team (m+1) m) (fun j => push d (Z j)) W 1=W := by
    funext j
    by_cases hj : j∈q.S <;> simp [shifted,hj]
  change Law _ _ _ _ _ _ _ _ (shifted q.S 0 (fun j => push d (Z j)) W 1) _
  rw [hw]
  exact expand _ _ _ _ _ _ _ _ _ d h
end

#print axioms enlarge
#print axioms raise_A
#print axioms raise_B
#print axioms raise_H
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57


/-! Identifying three classes of parameters in order: transfer
coefficients, middle vectors, then all third factors. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
variable {P Q : U → V → W → Prop}

structure Concord (P : U → V → W → Prop) : Prop where
  witness : ∃ u v w,P u v w
  front : ∀ v w x y p,P (line p x y) v w →
    Contact.Generic (fun e : Unit → ℂ => P (line (e ()) x y) v w)
  mid : ∀ u w x y p,P u (line p x y) w →
    Contact.Generic (fun e : Unit → ℂ => P u (line (e ()) x y) w)
  last : ∀ u v x y p,P u v (line p x y) →
    Contact.Generic (fun e : Unit → ℂ => P u v (line (e ()) x y))

theorem Concord.and (hP : Concord P) (hQ : Concord Q) :
    Concord (fun x y z => P x y z ∧ Q x y z) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  constructor
  · obtain ⟨x,y,z,h⟩ := hP.witness
    obtain ⟨a,b,c,g⟩ := hQ.witness
    obtain ⟨u,hu,hu'⟩ := ((hP.front y z x a 0 (by simpa [line] using h)).and
      (hQ.front b c x a 1 (by simpa [line] using g))).nonempty
    obtain ⟨v,hv,hv'⟩ := ((hP.mid (line (u ()) x a) z y b 0 (by simpa [line] using hu)).and
      (hQ.mid (line (u ()) x a) c y b 1 (by simpa [line] using hu'))).nonempty
    obtain ⟨w,hw,hw'⟩ :=
      ((hP.last (line (u ()) x a) (line (v ()) y b) z c 0 (by simpa [line] using hv)).and
        (hQ.last (line (u ()) x a) (line (v ()) y b) z c 1 (by simpa [line] using hv'))).nonempty
    exact ⟨_,_,_,hw,hw'⟩
  · intro v w x y p h
    exact (hP.front v w x y p h.1).and (hQ.front v w x y p h.2)
  · intro u w x y p h
    exact (hP.mid u w x y p h.1).and (hQ.mid u w x y p h.2)
  · intro u v x y p h
    exact (hP.last u v x y p h.1).and (hQ.last u v x y p h.2)

variable {b l r m n h c : ℕ}

theorem stable (T : Vec r) (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (Y : V → Team m b × Team r b × Team h b)
    (Z : U → W → Team m c × Team r c × Team h c)
    (hy : ∀ x y e,Y (line e x y)=line e (Y x) (Y y))
    (hp : ∀ v x y e,Z (line e x y) v=line e (Z x v) (Z y v))
    (hz : ∀ a x y e,Z a (line e x y)=line e (Z a x) (Z a y))
    (hw : ∃ p y z,Law T D S E (Y y).1 (Y y).2.1 (Y y).2.2
      (Z p z).1 (Z p z).2.1 (Z p z).2.2) :
    Concord (fun p y z => Law T D S E (Y y).1 (Y y).2.1 (Y y).2.2
      (Z p z).1 (Z p z).2.1 (Z p z).2.2) := by
  refine ⟨hw,?_,?_,?_⟩
  · intro v w x y p h
    rw [hp] at h
    have ha := third_law T D S E (Y v).1 (Y v).2.1 (Y v).2.2
      (Z x w).1 (Z x w).2.1 (Z x w).2.2 (Z y w).1 (Z y w).2.1 (Z y w).2.2 p h
    exact ha.mono (fun e he => by rw [hp];exact he)
  · intro u w x y p h
    rw [hy] at h
    have ha := middle_law T D S E (Y x).1 (Y x).2.1 (Y x).2.2
      (Z u w).1 (Z u w).2.1 (Z u w).2.2 (Y y).1 (Y y).2.1 (Y y).2.2 p h
    exact ha.mono (fun e he => by rw [hy];exact he)
  intro u v x y p h
  rw [hz] at h
  have ha := third_law T D S E (Y v).1 (Y v).2.1 (Y v).2.2
    (Z u x).1 (Z u x).2.1 (Z u x).2.2 (Z u y).1 (Z u y).2.1 (Z u y).2.2 p h
  exact ha.mono (fun e he => by rw [hz];exact he)

#print axioms Concord.and
#print axioms stable
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
