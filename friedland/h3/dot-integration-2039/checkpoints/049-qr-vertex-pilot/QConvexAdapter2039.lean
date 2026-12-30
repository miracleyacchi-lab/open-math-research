import V24Exclusion1134
import QExactReject2039

/-!
Source candidate: reuse the *actual* existing V24Exclusion1134.reject115,
not a substituted arithmetic approximation. The exact two-case fallback
retains the same necessary (49),(50) equations. Geometry proving those
necessary inequalities and marked quotient remains separate.
-/
namespace FAHall2039
open RectangularH3.AppendixV
set_option Elab.async false

theorem qReuseReject2039 {b l E c r t k w g D:ℕ}
    (lc:l<c) (ht:2≤t) (hw:0<w) (wL:w<l) (hg:0<g)
    (pe:w+g≤E) (cost:1+r*w≤D+c*(w+g))
    (dim:g≤E-l) (arm:g≤(t-1)*w)
    (h49:(D:ℤ)+g*((l:ℤ)-w-deltaV b (l-w) w t)≤w*((E:ℤ)-(w+g)))
    (h50:D+k*(l-w)*g≤(w+g)*(E-(w+g))+
      min (B1 k w g) (min (B2 k l E t g) (B3 b k (l-w) w g)))
    (ok:scanV b l E c r t k (l-1)=true) : False :=
  reject115 lc ht hg pe cost dim arm h49 h50 (scanV_spec ok hw (by omega))

theorem qActualFallback2039 {b l E c r t k w g D:ℕ}
    (tb:t≤b) (hw:0<w) (wL:w<l) (hg:0<g)
    (pe:w+g≤E) (cost:1+r*w≤D+c*(w+g))
    (dim:g≤E-l) (arm:g≤(t-1)*w)
    (h49:(D:ℤ)+g*((l:ℤ)-w-deltaV b (l-w) w t)≤w*((E:ℤ)-(w+g)))
    (h50:D+k*(l-w)*g≤(w+g)*(E-(w+g))+
      min (B1 k w g) (min (B2 k l E t g) (B3 b k (l-w) w g)))
    (ok:qExactScan b l E c r t k=true) : False := by
  have δ:qDelta34 b l w t=deltaV b (l-w) w t := rfl
  have hδ:deltaV b (l-w) w t≤l-w := by
    unfold deltaV; split <;> omega
  have wl:w≤l := by omega
  have castδ:((l-w-deltaV b (l-w) w t:ℕ):ℤ)=
      (l:ℤ)-w-deltaV b (l-w) w t := by
    rw [Nat.cast_sub hδ,Nat.cast_sub wl]
  have castE:((E-(w+g):ℕ):ℤ)=(E:ℤ)-(w+g) := by
    rw [Nat.cast_sub pe,Nat.cast_add]
  have h4N:D+g*(l-w-deltaV b (l-w) w t)≤w*(E-(w+g)) := by
    exact_mod_cast (show ((D+g*(l-w-deltaV b (l-w) w t):ℕ):ℤ)≤
      ((w*(E-(w+g)):ℕ):ℤ) by
        simpa only [Nat.cast_add,Nat.cast_mul,castδ,castE] using h49)
  rw [←δ] at h4N
  exact qExactReject2039 hw wL hg dim arm pe cost h4N h50 ok

#print axioms qReuseReject2039
#print axioms qActualFallback2039
end FAHall2039
