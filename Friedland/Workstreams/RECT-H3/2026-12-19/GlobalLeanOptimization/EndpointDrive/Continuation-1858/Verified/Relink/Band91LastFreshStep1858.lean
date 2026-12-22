import Band91SingleOldStep1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91LastFreshPost1858 {d p m f : ℕ}
    (fresh : Matrix (Fin 35) (Fin 11) (ZMod 1009))
    (last : Fin p)
    (j : Fin d ⊕ (Fin p × Fin 11) ≃ Fin m)
    (N : Matrix (Fin m) (Fin f) (ZMod 1009)) :
    Matrix (Fin 35) (Fin f) (ZMod 1009) :=
  fresh * N.submatrix (fun q => j (.inr (last,q))) id

theorem band91_last_fresh_step1858 {d p m f : ℕ}
    (s : Fin 91 → Fin 35 → ZMod 1009)
    (oldHi endHi nextLo : ℕ)
    (u : Fin d → ZMod 1009) (v : Fin p → Fin 11 → ZMod 1009)
    (fresh : Fin p → Matrix (Fin 35) (Fin 11) (ZMod 1009)) (last : Fin p)
    (A : Matrix (Fin 24) (Fin m) (ZMod 1009))
    (N : Matrix (Fin m) (Fin f) (ZMod 1009))
    (j : Fin d ⊕ (Fin p × Fin 11) ≃ Fin m) (k : Fin f → Fin m)
    (hreconstruct : ∀ x : Fin m → ZMod 1009, A.mulVec x = 0 → N.mulVec (x ∘ k) = x)
    (hOldZero : u = 0 → ∀ i : Fin 91, i.val < oldHi → s i = 0)
    (hFresh : ∀ i : Fin 91, oldHi ≤ i.val → i.val < endHi →
      ∃ a : Fin p, (fresh a).mulVec (v a) = s i)
    (hLast : ∀ i : Fin 91, nextLo ≤ i.val → i.val < endHi →
      (fresh last).mulVec (v last) = s i)
    (hZero : A.mulVec (bandJoin1818 u v ∘ j.symm) = 0) :
    bandCarry1818 s nextLo endHi (fun _ => band91LastFreshPost1858 (fresh last) last j N) := by
  let x := bandJoin1818 u v ∘ j.symm
  let z := x ∘ k
  have hN : N.mulVec z = x := hreconstruct x hZero
  have hproj : (N.submatrix (fun q => j (.inr (last,q))) id).mulVec z = v last := by
    funext q
    have e := congrFun hN (j (.inr (last,q)))
    change (N.mulVec z) (j (.inr (last,q))) = _
    exact e.trans (by simp only [x, Function.comp_apply,Equiv.symm_apply_apply,bandJoin1818,Sum.elim_inr])
  refine ⟨z, ?_, ?_⟩
  · intro i hlo hhi
    change ((fresh last) * N.submatrix (fun q => j (.inr (last,q))) id).mulVec z = s i
    rw [← Matrix.mulVec_mulVec,hproj]
    exact hLast i hlo hhi
  · intro hz
    have hx : x = 0 := hN.symm.trans (by rw [hz, Matrix.mulVec_zero])
    have hflat (a : Fin d ⊕ (Fin p × Fin 11)) : bandJoin1818 u v a = 0 := by
      have e := congrFun hx (j a)
      simpa only [x,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using e
    have hu : u = 0 := funext fun a => hflat (.inl a)
    intro i hi
    by_cases ho : i.val < oldHi
    · exact hOldZero hu i ho
    · obtain ⟨a,ha⟩ := hFresh i (Nat.le_of_not_gt ho) hi
      have hv : v a = 0 := funext fun b => hflat (.inr (a,b))
      rw [hv,Matrix.mulVec_zero] at ha
      exact ha.symm

#print axioms band91_last_fresh_step1858
end RectangularH3.LowDeficit.BAND
