import DonorSingleG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}

def freezeTilt (p : Par a b c r → ℂ) : TiltPar a b c → ℂ := fun (i,k) => p (.inr i,k)
def LEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) := (Packet.limitRows (packetEta e R p)).comap flatSmall.toLinearMap

theorem fixed_mem (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (p : Par a b c r → ℂ)
    (x : Small a b c) (h : ∀ η, x ∈ qEta e R η p) : x ∈ LEta e R p :=
  Packet.constant_mem fun η _ => (flat_mem x).2 (h η)

theorem oldY_LEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (p : Par a b c r → ℂ)
    (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    support i (strip (yOld p s.val.1) 0) ∈ LEta e R p :=
  oldY_limit e R p h i s

theorem oldZ_LEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (p : Par a b c r → ℂ)
    (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    support i (strip 0 (zOld p s.val.1)) ∈ LEta e R p :=
  oldZ_limit e R p h i s

theorem strip_pair_mem {a b c : ℕ} (S : Submodule ℂ (Small a b c))
    (i : Fin a) {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c)
    (hy : ∀ t, support i (strip (y t) 0) ∈ S)
    (hz : ∀ t, support i (strip 0 (z t)) ∈ S)
    (U : Vec b) (hU₀ : U ∈ oldSpace y) (V : Vec c) (hV₀ : V ∈ oldSpace z) :
    support i (strip U V) ∈ S := by
  classical
  rw [oldSpace,Submodule.mem_span_range_iff_exists_fun] at hU₀ hV₀
  obtain ⟨u,hu⟩ := hU₀
  obtain ⟨v,hv⟩ := hV₀
  have hU := S.sum_mem (t:=Finset.univ) (fun t _ => S.smul_mem (u t) (hy t))
  have hV := S.sum_mem (t:=Finset.univ) (fun t _ => S.smul_mem (v t) (hz t))
  have hh := S.add_mem hU hV
  have he : ((∑ t, u t • (y t, (0:Vec c))) + ∑ t, v t • ((0:Vec b), z t))=(U,V) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using hu
    · simpa [Prod.snd_sum] using hv
  have h := congrArg (locLin i) he
  simp only [map_add,map_sum,map_smul] at h
  change locLin i (U,V) ∈ S
  rw [← h]
  exact hh

theorem differences_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (p : TiltPar a b c → ℂ) (i k : Fin a) (u : Diff i k → ℂ) :
    let U := ∑ j : Diff i k, u j • dd (tiltU p) i j.val k
    let V := ∑ j : Diff i k, u j • dd (tiltV p) i j.val k
    ((hardMatrix y z hy hz i k).map (eval p)).mulVec u =
      Sum.elim (qmap y hy U) (qmap z hz V) := by
  classical
  funext j
  cases j with
  | inl j =>
    simp [Matrix.mulVec,dotProduct,hardMatrix_eval,mul_comm,map_sum]
  | inr j =>
    simp [Matrix.mulVec,dotProduct,hardMatrix_eval,mul_comm,map_sum]

theorem all_strips_of_aug {e : Fin r → Bool → Fin a} {R : Fin r → Option (Fin a)}
    {p : Par a b c r → ℂ} (h : ∀ t, e t false ≠ e t true) (i k : Fin a) (hk : k ≠ i)
    (hy : LinearIndependent ℂ (fun s : Inc r e i => yOld p s.val.1))
    (hz : LinearIndependent ℂ (fun s : Inc r e i => zOld p s.val.1))
    (U₀ : Vec b) (V₀ : Vec c) (h₀ : support i (strip U₀ V₀) ∈ LEta e R p)
    (hs : Function.Surjective (aug
      ((hardMatrix (fun s : Inc r e i => yOld p s.val.1)
        (fun s : Inc r e i => zOld p s.val.1) hy hz i k).map (eval (freezeTilt p)))
      (Sum.elim (qmap _ hy U₀) (qmap _ hz V₀))).mulVec) :
    ∀ U V, support i (strip U V) ∈ LEta e R p := by
  classical
  let S := LEta e R p
  let M : (Vec b × Vec c) →ₗ[ℂ] Small a b c := locLin i
  let y := fun s : Inc r e i => yOld p s.val.1
  let z := fun s : Inc r e i => zOld p s.val.1
  intro U V
  obtain ⟨u,hu⟩ := hs (Sum.elim (qmap y hy U) (qmap z hz V))
  have eU : tiltU (freezeTilt p) = yNew p := rfl
  have eV : tiltV (freezeTilt p) = zNew p := rfl
  let q := fun j : Diff i k => u (some j)
  let X : Diff i k → Vec b × Vec c := fun j => (dd (yNew p) i j.val k,dd (zNew p) i j.val k)
  let W := u none • (U₀,V₀) + ∑ j, q j • X j
  have he : W.1 + (U-W.1)=U ∧ W.2+(V-W.2)=V := by constructor <;> abel
  have hWu : U-W.1 ∈ oldSpace y := by
    apply (qmap_zero_iff y hy _).1
    rw [map_sub,sub_eq_zero]
    rw [aug_eval,differences_mulVec,eU,eV] at hu
    have hh (j) := congrFun hu (.inl j)
    funext j
    simpa [W,X,q,y,Prod.fst_sum,map_add,map_smul,map_sum] using (hh j).symm
  have hWv : V-W.2 ∈ oldSpace z := by
    apply (qmap_zero_iff z hz _).1
    rw [map_sub,sub_eq_zero]
    rw [aug_eval,differences_mulVec,eU,eV] at hu
    have hh (j) := congrFun hu (.inr j)
    funext j
    simpa [W,X,q,z,Prod.snd_sum,map_add,map_smul,map_sum] using (hh j).symm
  have hM : M W ∈ S := by
    simp only [W,map_add,map_smul,map_sum]
    apply S.add_mem (S.smul_mem _ h₀)
    apply S.sum_mem
    intro j _
    exact S.smul_mem _ (fixed_mem e R p _ (fun η => difference_eta e R η p i k j.val hk j.property.1))
  have hh := S.add_mem hM
    (strip_pair_mem S i y z (oldY_LEta e R p h i) (oldZ_LEta e R p h i) _ hWu _ hWv)
  have he' : W + (U-W.1,V-W.2) = (U,V) := Prod.ext he.1 he.2
  have H := congrArg M he'
  rw [map_add] at H
  change M (U,V) ∈ S
  rw [← H]
  exact hh

#print axioms all_strips_of_aug
end
end RectangularH3.G59
