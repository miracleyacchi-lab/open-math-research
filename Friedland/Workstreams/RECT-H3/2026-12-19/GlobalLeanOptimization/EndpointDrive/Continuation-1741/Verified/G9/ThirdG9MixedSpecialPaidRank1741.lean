import ThirdG9MixedSpecialRank1521
import ThirdG9NormalizedNativeBin1034
import ThirdG9MixedSpecialTagExact1616

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The special receiver's selected normalized rows are the rows of
its actual retained book, with a selected centre precisely at the
original paid target of this receiver. -/
theorem g9_mixed_special_paid_rank1741 {a b L t q R c : ℕ}
    (own : Fin R → Fin c) (key : Equiv.Perm (Fin R))
    (P : Fin c) (W : Finset (Fin R)) (target : Fin R → Finset (Fin c))
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (ha : 2*t+1≤a) (hab : a≤b)
    (hL : L+2=a+b) (hFour : 4*t≤L) (hGap : R+t*(L-t+1)=a*b)
    (hCount : W.card=R-(t-q)-3) (hN : t-q+3≤R) (htR : t≤R) :
    let ord := g9RestrictedChronological0453 key W
    let part := fun k : ℕ => if hk : k<W.card then own (ord ⟨k,hk⟩).val else P
    ∀ (slot : G8OriginalStarPlacement0245 W.card part),
    let shape := g8_original_star_shape0245 part slot
    (∀ z, (shape z).legal (max 3 q+1)) →
    (2*(∑ z,(shape z).degree)=q*(L-2*t+q+1)-1) →
    (∀ ix : Fin W.card, g8_original_star_selector0245 part slot ix.val → target (ord ix).val={P}) →
    let chosen := Finset.univ.filter (fun x => target x={P})
    let pick := fun x : Fin R => if x∈chosen then some P else none
    let E := G9NormalizedNativeBin1034 own key W pick P
    ∃ raw, Function.Surjective
      ((g9NormalizedFamily0945 (I:=Fin (a-(t-q))) (J:=Fin (b-(t-q)))
        (fun e : E => g9NormalizedNativeL1034 e) (fun e : E => g9NormalizedNativeK1034 e)
        (fun e : E => e.val.2)).map (eval raw)).mulVec := by
  classical
  intro ord part slot shape hLegal hMass hRead chosen pick E
  let le : E → Fin W.card := g9NormalizedNativeL1034
  let ke : E → Fin W.card := g9NormalizedNativeK1034
  let rev : E → Bool := fun e => e.val.2
  have hPart (ix : Fin W.card) : part ix.val=own (ord ix).val := by simp [part,ix.isLt]
  have hSel (ix : Fin W.card) (h : g8_original_star_selector0245 part slot ix.val) :
      pick (ord ix).val=some P := by
    have ht' : target (ord ix).val={P} := hRead ix h
    have hx : (ord ix).val∈chosen := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩
    exact if_pos hx
  have hE := g9_normalized_native_bin_hEdges1034 own key W pick P part
    (g8_original_star_selector0245 part slot) hPart hSel
  exact g9_mixed_special_rank1521 le ke rev part
    (g8_original_star_selector0245 part slot) hE a b L t q R shape ht hq hqt ha hab hL hFour hGap
    hCount hN htR (g8_original_star_shape_flags0245 part slot) hLegal hMass

end
end RectangularH3.ThirdG9
