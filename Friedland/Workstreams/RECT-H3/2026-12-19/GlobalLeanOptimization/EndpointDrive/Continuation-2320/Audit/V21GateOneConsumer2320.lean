import CentralDeficitReadback2320
import Lean.Elab.Tactic.Omega

namespace RectangularH3.V21Windows

def firstBoundTest (a : ℕ) (R : Rect) (gate : ℕ) : Bool :=
  decide (gate=1 ∧ 25≤a ∧ 0<R.b₀ ∧ 4≤centralS a R.b₀ R.t₁ ∧
    sideL a R.b₁ ≤ centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1))

/-- The rectangle tree really consumes one proved V21 leaf class, expressed
using the official deficit. This is not an 8.18 rank certificate. -/
theorem firstBound_checked2320 (a : ℕ) (R : Rect) (tree : CentralCert)
    (h : checkCentral firstBoundTest a R tree = true) :
    ∀ b t, OnRect a R b t →
      let E := RectangularH3.deficit a b (sideL a b+t)
      let s := E / sideL a b
      4≤s ∧ (s+1)*sideL a b-s*(s+1)≤E := by
  have hh := checkCentral_sound2320 firstBoundTest (fun _ _ _ => True)
    (fun a b t =>
      let E := RectangularH3.deficit a b (sideL a b+t)
      let s := E / sideL a b
      4≤s ∧ (s+1)*sideL a b-s*(s+1)≤E) ?_ a tree R h
  · exact fun b t hb => hh b t hb True.intro
  · intro a' R' g hg b t hb _
    have hi := of_decide_eq_true hg
    rcases hi with ⟨_,ha,hB,hs,hu⟩
    have ha' : 4≤a' := by omega
    rw [← centralE_is_actual_deficit2320 (b:=b) (t:=t) ha']
    exact central_first_rect2320 a' R' ha hB hs hu hb

theorem firstBound_rect40_2320 {b t : ℕ} (hb₀ : 90≤b) (hb₁ : b≤110)
    (ht₀ : 5≤t) (ht₁ : t≤20) :
    let E := RectangularH3.deficit 40 b (sideL 40 b+t)
    let s := E / sideL 40 b
    4≤s ∧ (s+1)*sideL 40 b-s*(s+1)≤E :=
  firstBound_checked2320 40 ⟨90,110,5,20⟩ (.leaf 1) (by decide) b t
    ⟨hb₀,hb₁,ht₀,ht₁,by omega⟩

#print axioms firstBound_checked2320
#print axioms firstBound_rect40_2320

end RectangularH3.V21Windows
