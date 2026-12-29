import Narrow740
import Core738

namespace RectangularH3.Broad331
set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 80000
variable {a b c : ℕ}

/-- The two overlapping ranges leave no exceptional width, including b=4a. -/
theorem all31 (ha : 48≤a) (ab : a≤b) (lo : L a b+5≤c) (hi : c≤L a b+31) :
    GridSpan a b c (expected a b c) := by
  rcases lt_or_ge b (4*a) with h|h
  · exact narrow ha ab h lo (by omega)
  rcases ready31 ha ab lo hi with e|⟨hb,wide,lim⟩
  · exact V24Central.initial4 (by omega) h lo (.inr e)
  have ll : L a b+2=a+b:=by unfold L;omega
  exact CentralC54.grid (by omega) hb wide lo (largeGap ha ab (by omega) (by omega)) lim

def solved (a b c : ℕ) : Prop :=
  c≤L a b+31 ∨ (b<4*a ∧ c≤L a b+41) ∨
  (4*a≤b ∧ 2*(expected a b c/a)-b<14) ∨
  reached a b c ∨ Spots326.Float341.test a b c (expected a b c)

theorem solvedGrid (ha : 48≤a) (ab : a≤b) (lo : L a b+5≤c) (h : solved a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|⟨s,h⟩|⟨w,h⟩|h|h
  · exact all31 ha ab lo h
  · exact narrow ha ab s lo h
  · exact V24Central.initial4 (by omega) w lo (.inr h)
  · exact reachedGrid ha ab (by omega) h
  exact anytime h

theorem reduceLower (hc : c+54≤2*L a b) (old : b<440 ∨ b<9*a) (h : ¬solved a b c) :
    a≤134 ∧ b≤1205 ∧ c≤2620 ∧ (a≤98 ∨ 4*a<b) ∧ L a b+32≤c ∧
    ((b<4*a ∧ L a b+42≤c) ∨ (4*a≤b ∧ 14≤2*(expected a b c/a)-b)) ∧
    (expected a b c/c)*(expected a b c/c-1)<2*((L a b+1)/2)+12 ∧
    ¬Spots326.Float341.test a b c (expected a b c) := by
  have g : ¬reached a b c := fun v => h (.inr (.inr (.inr (.inl v))))
  obtain ⟨x,y,z,d,s⟩:=bound hc old g
  unfold solved at h
  refine ⟨x,y,z,d,?_,?_,s,fun v=>h (.inr (.inr (.inr (.inr v))))⟩ <;> omega
#check all31
#check solvedGrid
#check reduceLower
#print axioms all31
#print axioms solvedGrid
#print axioms reduceLower
end RectangularH3.Broad331

namespace RectangularH3.Broad331
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 130000
variable {a b c : ℕ}
theorem central741 (ha : 48≤a) (ab : a≤b) (_ba : 9*a≤b)
    (lo : L a b≤c) (hi : c+54≤2*L a b) :
    3*(2*(expected a b c/a)-b)+32≤b := by
  let q := expected a b c/a
  let l := L a b
  have ll : l+2=a+b := by unfold l L;omega
  change c+54≤2*l at hi
  have high : expected a b c*(c+l)<c*a*b+(c+l) := (value ha ab lo).2
  have f : q*a≤expected a b c := Nat.div_mul_le_self _ _
  have upper : 48*q*(c+l)≤48*b*c+c+l := by
    apply Nat.le_of_mul_le_mul_left (c:=a) _ (by omega)
    have t := Nat.mul_le_mul_right (c+l) f
    have v := Nat.mul_le_mul_right (c+l) (show 48≤a by omega)
    nlinarith only [high,t,v]
  have lower : 48*b*c+257*(c+l)≤32*b*(c+l) := by
    have t := Nat.mul_le_mul_left b hi
    have z : 257*(c+l)≤864*b := by omega
    nlinarith only [t,z]
  have concl : 48*q+256≤32*b := by
    apply Nat.le_of_mul_le_mul_right (c:=c+l) _ (by omega)
    rw [Nat.add_mul]
    omega
  unfold q at concl
  omega

theorem old741 (ha : 48≤a) (ab : a≤b) (lo : L a b+5≤c) (le : c+54≤2*L a b)
    (miss:¬ GridSpan a b c (expected a b c)) : b<440 ∨ b<9*a := by
  by_contra! h
  exact miss (CentralC54.grid (by omega) h.1 h.2 lo (largeGap ha ab (by omega) (by omega))
    (central741 ha ab h.2 (by omega) le))
#print axioms old741
end RectangularH3.Broad331
