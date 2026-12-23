import FourV24SideGeneric1442
import FourV24SideWitness1442
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- Put the two original ordered groups into the same full raw space.
No independent copies of the original per-label coordinates. -/
theorem side_raw_witness1442 {b n l m D k r:ℕ}
    (J:Fin m↪Fin r) (H:Fin n↪Fin r) (hdis:∀i j,J i≠H j)
    (s:Fin n→ℂ) (y:Fin n→Fin b→ℂ) (hs:Function.Injective s)
    (hY:Function.Surjective (Matrix.of (fun v j=>y j v)).mulVec)
    (P:Matrix (Fin k) (Fin 2×Fin b) ℂ) (hP:Function.Surjective P.mulVec)
    (hKer:LinearMap.range (pairMatrix1302 s y).mulVecLin=LinearMap.ker P.mulVecLin)
    (t:Fin m→ℂ) (Y:Matrix (Fin b) (Fin m) ℂ) (ζ:Fin m→Fin l→ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ)
    (hSrc:Function.Surjective Y.mulVec) (hw:∀j,Y.mulVec (w j)=0)
    (hRank:Function.Injective (paperRawQuotientTests1405 t ζ Y w u P).mulVec) :
    Contact.Generic (fun p:SideRaw1442 r b (n+l)→ℂ=>
      ∃ w':Fin D→Fin m→ℂ, (∀j,(sideSourceY1442 J p).mulVec (w' j)=0) ∧
        Function.Surjective (sideWitnessMatrix1442 J H p w' u).mulVec) := by
  classical
  let t₀:=Function.extend J t (Function.extend H s (fun _=>0))
  let y₀:=Function.extend J (fun i v=>Y v i) (Function.extend H y (fun _ _=>0))
  let Z:Fin m→Fin (n+l)→ℂ:=fun j=>Fin.addCases (fun _=>0) (ζ j)
  let z:Fin n→Fin (n+l)→ℂ:=fun j=>Pi.single (Fin.castAdd l j) 1
  let z₀:=Function.extend J Z (Function.extend H z (fun _ _=>0))
  let p:SideRaw1442 r b (n+l)→ℂ:=fun
    | .inl j=>t₀ j
    | .inr (.inl (j,v))=>y₀ j v
    | .inr (.inr (j,k))=>z₀ j k
  have hJ (j:Fin n):¬∃i,J i=H j := by rintro ⟨i,he⟩;exact hdis i j he
  have ht₁:sideRawSlope1442 p∘J=t := by
    funext i
    change t₀ (J i)=t i
    unfold t₀
    rw [J.injective.extend_apply]
  have ht₂:sideRawSlope1442 p∘H=s := by
    funext j
    change t₀ (H j)=s j
    unfold t₀
    rw [Function.extend_apply' _ _ _ (hJ j),H.injective.extend_apply]
  have hy₁:sideSourceY1442 J p=Y := by
    ext v i
    change y₀ (J i) v=Y v i
    unfold y₀
    rw [J.injective.extend_apply]
  have hy₂:sideRawY1442 p∘H=y := by
    funext j
    change y₀ (H j)=y j
    unfold y₀
    rw [Function.extend_apply' _ _ _ (hJ j),H.injective.extend_apply]
  have hz₁:sideRawZ1442 p∘J=Z := by
    funext i
    change z₀ (J i)=Z i
    unfold z₀
    rw [J.injective.extend_apply]
  have hz₂:sideRawZ1442 p∘H=z := by
    funext j
    change z₀ (H j)=z j
    unfold z₀
    rw [Function.extend_apply' _ _ _ (hJ j),H.injective.extend_apply]
  have hS:=side_witness1442 s y hs hY P hP hKer t Y ζ w u hRank
  apply side_rank_generic1442 J H p w u
  · rwa [hy₁]
  · rwa [hy₁]
  · unfold sideWitnessMatrix1442
    rw [ht₁,ht₂,hy₁,hy₂,hz₁,hz₂]
    exact hS

theorem side_raw_distinct1442 {r b c:ℕ}:
    Contact.Generic (fun p:SideRaw1442 r b c→ℂ=>Function.Injective (sideRawSlope1442 p)) := by
  classical
  apply (Contact.generic_forall (fun i:Fin r=>Contact.generic_forall (fun j:Fin r=>show
    Contact.Generic (fun p:SideRaw1442 r b c→ℂ=>i≠j→sideRawSlope1442 p i≠sideRawSlope1442 p j) from by
      by_cases h:i=j
      · exact ⟨1,one_ne_zero,fun _ _ hh=>False.elim (hh h)⟩
      · let q:MvPolynomial (SideRaw1442 r b c) ℂ:=X (.inl i)-X (.inl j)
        have hq:q≠0 := by
          intro hz
          have hh:=congrArg (eval (fun a:SideRaw1442 r b c=>if a=.inl i then 1 else 0)) hz
          simp [q,Ne.symm h] at hh
        exact ⟨q,hq,fun p hp _=>by
          intro he
          apply hp
          change p (.inl i)=p (.inl j) at he
          simp only [q,map_sub,eval_X,he,sub_self]⟩))).mono
  intro p h i j he
  by_contra hn
  exact h i j hn he

#print axioms side_raw_witness1442
#print axioms side_raw_distinct1442
end
end RectangularH3.Four.V24
