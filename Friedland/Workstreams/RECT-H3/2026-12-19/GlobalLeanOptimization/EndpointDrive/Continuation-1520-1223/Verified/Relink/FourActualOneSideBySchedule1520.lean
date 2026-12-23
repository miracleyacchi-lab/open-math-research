import FourOneSideFromSchedule1405
import FourActualPairFrame1405
import FourV24RawWitness1442
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- General §6.14 one-side direct witness from the paper's exact
integer budget. The third factor and actual receiver frame use the
original labels in the full raw space. -/
theorem actual_one_side_by_schedule1520 {b c m n D k l r:ℕ}
    (J:Fin m↪Fin r) (H:Fin n↪Fin r) (hdis:∀i j,J i≠H j)
    (hD:0<D) (_hk:D+2≤k) (hk':k<b)
    (hb:k+D-1≤b) (hm:m=b+D) (hn:n=2*b-k) (hc:c=n+l)
    (hSchedule : ∃ (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
      (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ),
      ((∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (ordinaryIdx1405 0) ∧ 2≤W (ordinaryIdx1405 1))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0) :
    ∃u:ℕ,Contact.Generic (fun p:SideRaw1442 r b c→ℂ=>
      ∃w:Fin D→Fin m→ℂ,(∀j,(sideSourceY1442 J p).mulVec (w j)=0) ∧
        Function.Surjective (sideWitnessMatrix1442 J H p w u).mulVec) := by
  subst c
  subst n
  have hdim : 0*l+m=m := by omega
  have hR:=paper_one_side_from_schedule1405 (l:=l) (k:=k) (q:=0) (v:=m) hD hb (by simpa using hm)
    (by rw [hdim]; exact hSchedule)
  rw [hdim] at hR
  obtain ⟨e,W,hSum,t,ζ,ht,ht0,hζ,Y,w,P,hY,hw,hRank⟩:=hR
  let u:=W ⟨0,hD⟩+1
  obtain ⟨Y₀,P₀,s,y,hSrc,hw₀,hs,hy,hP,_,hKer,hRank'⟩:=
    paper_actual_pair_frame1405 hSum hk' t ζ Y w u hY hw ⟨P,hRank⟩
  exact ⟨u,side_raw_witness1442 J H hdis s y hs hy P₀ hP hKer t Y₀ ζ w u hSrc hw₀ hRank'⟩

#print axioms actual_one_side_by_schedule1520
end
end RectangularH3.Four.V24
