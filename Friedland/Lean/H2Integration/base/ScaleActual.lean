import VariableWidth
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {B D : Type} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]

def ratio (s t z : ℂ) := (z-s)/(z-t)

theorem ratio_ne (s t x y : ℂ) (hst : s≠t) (hxy : x≠y) (hx : x≠t) (hy : y≠t) :
    ratio s t x ≠ ratio s t y := by
  intro e
  have h := (div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)).mp e
  apply (mul_ne_zero (sub_ne_zero.mpr hst) (sub_ne_zero.mpr hxy))
  linear_combination h

open TriangularRightChart in
theorem scale_actual (lam : Fin 3 → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0)
    (z : D → ℂ) (hz : Function.Injective z) (hznon : ∀ l,z l≠0)
    (hzl : ∀ l i,z l≠lam i) (S : B → Fin 3 → ℂ) (hS : ∀ b i,S b i≠0)
    (M : B → D → ℂ) :
    ∃ p : Param (paths B D) → ℂ, MvPolynomial.eval p (jointRegular (paths B D) lam)≠0 ∧
      ∀ i l b,across (actualPoleMoment (paths B D) p (lam i)) l b =
        S b i * ratio (lam 0) (lam i) (z l) * M b l := by
  classical
  let v := fun b i => lam i / S b i
  have hv (b i) : v b i ≠ 0 := div_ne_zero (hn i) (hS b i)
  obtain ⟨f,hs,hdisj⟩ := PoleQuartic.disjoint_quartics 3 (by decide) le_rfl lam hi v hv
    (insert 0 (Set.range z)) ((Set.finite_range z).insert 0)
  have hfzero (b) : (f b).eval 0≠0 := (hs b).2.2.2.1 _ (Set.mem_insert _ _)
  have hfz (b l) : (f b).eval (z l)≠0 :=
    (hs b).2.2.2.1 _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  have hflam (b i) : (f b).eval (lam i)≠0 := ((hs b).2.2.1 i).symm ▸ hv b i
  choose x hx hroot hf using fun b => PoleQuartic.quartic_as_nodal
    (f b) (hs b).1 (hs b).2.1 (hs b).2.2.2.2
  have hx0 (b : B) (i : Fin 4) : x b i≠0 := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hfzero b h
  have hxl (b : B) (i : Fin 4) (p : Fin 3) : x b i≠lam p := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hflam b p h
  have hxz (b : B) (i : Fin 4) (l : D) : x b i≠z l := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hfz b l h
  have hnodes : Function.Injective (TriangularRightChart.nodes x z) := by
    rintro ⟨g,i⟩ ⟨h,j⟩ he
    rcases g with g|g <;> rcases h with h|h
    · change x g i=x h j at he
      have hgh : g=h := by
        by_contra hne
        have hz' : (f h).eval (x g i)=0 := by rw [he]; exact hroot h j
        exact hdisj g h hne (x g i) (hroot g i) hz'
      subst h
      have hij : i=j := hx g he
      subst j
      rfl
    · exact (hxz g i h he).elim
    · exact (hxz h j g he.symm).elim
    · have hgh : g=h := hz he
      subst h
      have hij : i=j := Subsingleton.elim (α := Fin 1) _ _
      subst j
      rfl
  have hnn : ∀ n,TriangularRightChart.nodes x z n≠0 := by
    rintro ⟨g,i⟩
    rcases g with g|g
    · exact hx0 g i
    · exact hznon g
  have hl : ∀ n i,TriangularRightChart.nodes x z n≠lam i := by
    rintro ⟨g,i⟩ p
    rcases g with g|g
    · exact hxl g i p
    · exact hzl g p
  let beta (b : B) (l : D) := M b l*(z l-lam 0)/(f b).eval (z l)
  obtain ⟨p,hp,he⟩ := simultaneous x z beta lam hnodes hnn hl
  refine ⟨p,hp,?_⟩
  intro i l b
  rw [he]
  simp only [explicitRight,hf,beta,(hs b).2.2.1 i,v,ratio]
  field_simp [hfz b l,hS b i,hn i,sub_ne_zero.mpr (hzl l i)]
end
end ResearchVerification.Friedland.RectH2.PoleCompression
