import PencilChoiceG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
def stripLin (b c : ℕ) : (Vec b × Vec c) →ₗ[ℂ] (CornerRow b c → ℂ) where
  toFun uv := strip uv.1 uv.2
  map_add' _ _ := by
    funext q
    rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩
    · simp [strip]
    · cases f <;> simp [strip]
    · cases f <;> simp [strip]
  map_smul' _ _ := by
    funext q
    rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩
    · simp [strip]
    · cases f <;> simp [strip]
    · cases f <;> simp [strip]
def locLin (i : Fin a) : (Vec b × Vec c) →ₗ[ℂ] Small a b c :=
  (supportLin i).comp (stripLin b c)

theorem donor_eta_relation (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i k : Fin a)
    (hk : k ≠ i) (u : Diff i k → ℂ) (A B : Inc r e i → ℂ)
    (hY : (∑ j : Diff i k, u j • dd (yNew p) i j.val k) =
      ∑ s, A s • yOld p s.val.1)
    (hZ : (∑ j : Diff i k, u j • dd (zNew p) i j.val k) =
      ∑ s, B s • zOld p s.val.1) (η : ℂ) :
    η • ((∑ s, A s • penY e R p h i s)+(∑ s, B s • penZ e R p h i s)) ∈ qEta e R η p := by
  classical
  let M : (Vec b × Vec c) →ₗ[ℂ] Small a b c := locLin i
  let X : Diff i k → Vec b × Vec c := fun j => (dd (yNew p) i j.val k,dd (zNew p) i j.val k)
  let Y : Inc r e i → Vec b × Vec c := fun s => (yOld p s.val.1,0)
  let Z : Inc r e i → Vec b × Vec c := fun s => (0,zOld p s.val.1)
  have he : (∑ j, u j • X j) = (∑ s, A s • Y s) + (∑ s, B s • Z s) := by
    apply Prod.ext
    · simpa [X,Y,Z,Prod.fst_sum] using hY
    · simpa [X,Y,Z,Prod.snd_sum] using hZ
  have hc := congrArg M he
  simp only [map_sum,map_add,map_smul] at hc
  have hD : (∑ j, u j • M (X j)) ∈ qEta e R η p :=
    (qEta e R η p).sum_mem (t := Finset.univ) (fun j _ =>
      (qEta e R η p).smul_mem (u j) (difference_eta e R η p i k j.val hk j.property.1))
  have hP : (∑ s, A s • (M (Y s) + η • penY e R p h i s)) +
      (∑ s, B s • (M (Z s) + η • penZ e R p h i s)) ∈ qEta e R η p :=
    (qEta e R η p).add_mem
      ((qEta e R η p).sum_mem (t := Finset.univ) (fun s _ =>
        (qEta e R η p).smul_mem (A s) (chosenY_mem e R η p h i s)))
      ((qEta e R η p).sum_mem (t := Finset.univ) (fun s _ =>
        (qEta e R η p).smul_mem (B s) (chosenZ_mem e R η p h i s)))
  have hh (d : ℂ) (x : Small a b c) : d • (η • x) = η • (d • x) := smul_comm _ _ _
  simp_rw [smul_add,hh,Finset.sum_add_distrib,← Finset.smul_sum] at hP
  have hsum : (∑ s, A s • M (Y s)) + η • (∑ s, A s • penY e R p h i s) +
      ((∑ s, B s • M (Z s)) + η • (∑ s, B s • penZ e R p h i s)) =
      (∑ j, u j • M (X j)) +
       η • ((∑ s, A s • penY e R p h i s)+(∑ s, B s • penZ e R p h i s)) := by
    rw [hc,smul_add]
    abel
  rw [hsum] at hP
  simpa only [add_sub_cancel_left] using (qEta e R η p).sub_mem hP hD

#print axioms donor_eta_relation
end
end RectangularH3.G59
