import SixOneLongTail135
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Rank consequence of the exact split-tail support, as an injective linear
map from the actual two-bin polynomial kernel to the remaining tail slots. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped Matrix
open Matrix Polynomial
noncomputable section
variable {F : Type*} [Field F] {ell : ℕ} [NeZero ell]

abbrev BinVec (F : Type*) [Semiring F] (ell : ℕ) := Fin ell → Polynomial F

def binAction (v : Fin ell) (u : Fin ell → F) (q : ℕ) :
    BinVec F ell →ₗ[F] BinVec F ell where
  toFun := (binH (Equiv.addRight v) u (splitExp q v)).mulVec
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' a x := Matrix.mulVec_smul _ a x

def binRead (v : Fin ell) (u : Fin ell → F) (q : ℕ) (i : Fin ell) (k : ℕ) :
    BinVec F ell →ₗ[F] F :=
  (lcoeff F k).comp ((LinearMap.proj i).comp (binAction v u q))

def binDegreeSub (v : Fin ell) (u : Fin ell → F) (q n : ℕ) :
    Submodule F (BinVec F ell) :=
  ⨅ j : Fin ell, (degreeLT F n).comap ((LinearMap.proj j).comp (binAction v u q))

def twoBinKernel (v : Fin ell) (u : Fin ell → F) (q : ℕ) (long : Bool) :
    Submodule F (BinVec F ell × BinVec F ell) :=
  (binDegreeSub v u q (q+1)).prod (binDegreeSub v u q (q+1+(if long then 1 else 0))) ⊓
    ⨅ j : Fin ell, LinearMap.ker ((binRead v u q j q).comp (LinearMap.fst F _ _) -
      (binRead v u q j 0).comp (LinearMap.snd F _ _))

theorem twoBinKernel_specs (v : Fin ell) (u : Fin ell → F) {q : ℕ}
    (long : Bool) (g : twoBinKernel v u q long) :
    (∀ j, (binAction v u q g.val.1 j).natDegree<q+1) ∧
    (∀ j, (binAction v u q g.val.2 j).natDegree<q+1+(if long then 1 else 0)) ∧
    (∀ j, (binAction v u q g.val.1 j).coeff q=(binAction v u q g.val.2 j).coeff 0) := by
  have h := g.property
  simp only [twoBinKernel,Submodule.mem_inf,Submodule.mem_prod,binDegreeSub,Submodule.mem_iInf,
    Submodule.mem_comap,mem_degreeLT,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.fst_apply,LinearMap.snd_apply,
    binRead,lcoeff_apply,sub_eq_zero] at h
  have hl (p : Polynomial F) {n : ℕ} (hn : 0<n) (hh : p.degree<n) : p.natDegree<n := by
    by_cases hp : p=0
    · simpa [hp] using hn
    · exact (natDegree_lt_iff_degree_lt hp).mpr hh
  exact ⟨fun j => hl _ (by omega) (h.1.1 j),fun j => hl _ (by omega) (h.1.2 j),h.2⟩

def tailCut (v : Fin ell) (long : Bool) : ℕ :=
  if long then v.val+v.val-ell else v.val+v.val

def tailIndex {ell : ℕ} {cut : ℕ} (i : Fin (ell-cut)) : Fin ell :=
  ⟨cut+i.val,by omega⟩

def tailMap (v : Fin ell) (u : Fin ell → F) (q : ℕ) (long : Bool) :
    twoBinKernel v u q long →ₗ[F] Fin (ell-tailCut v long) → F :=
  LinearMap.pi fun i => ((binRead v u q (tailIndex i) (q+(if long then 1 else 0))).comp
    (LinearMap.snd F _ _)).comp (twoBinKernel v u q long).subtype

theorem tailMap_injective (v : Fin ell) (u : Fin ell → F) {q : ℕ} (hq : 0<q)
    (hu : ∀ j,u j≠0) (long : Bool) (hh : long=true → ell≤v.val+v.val) :
    Function.Injective (tailMap v u q long) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro g hg
  obtain ⟨h1,h2,hl⟩ := twoBinKernel_specs v u long g
  have hcommon :
      lowerTail (tailCut v long)
        (fun j => (binAction v u q g.val.2 j).coeff (q+(if long then 1 else 0))) ∧
      ((fun j => (binAction v u q g.val.2 j).coeff (q+(if long then 1 else 0)))=0 →
        g.val.1=0 ∧ g.val.2=0) := by
    cases long with
    | false =>
      simpa [tailCut,binAction] using two_short_bins_tail v u hu hq g.val.1 g.val.2 h1
        (by simpa [binAction] using h2) hl
    | true =>
      simpa [tailCut,binAction] using short_long_bins_tail v u hu hq (hh rfl)
        g.val.1 g.val.2 h1 (by simpa [Nat.add_assoc,binAction] using h2) hl
  have hz : (fun j => (binAction v u q g.val.2 j).coeff (q+(if long then 1 else 0)))=0 := by
    funext j
    by_cases hj : j.val<tailCut v long
    · exact hcommon.1 j hj
    · let i : Fin (ell-tailCut v long) := ⟨j.val-tailCut v long,by omega⟩
      have he : tailIndex i = j := Fin.ext (by change tailCut v long + (j.val-tailCut v long)=j.val; omega)
      have hh := congrFun hg i
      change (binAction v u q g.val.2 (tailIndex i)).coeff (q+(if long then 1 else 0))=0 at hh
      rwa [he] at hh
  obtain ⟨hz1,hz2⟩ := hcommon.2 hz
  apply Subtype.ext
  exact Prod.ext hz1 hz2

theorem twoBinKernel_finrank_le (v : Fin ell) (u : Fin ell → F) {q : ℕ} (hq : 0<q)
    (hu : ∀ j,u j≠0) (long : Bool) (hh : long=true → ell≤v.val+v.val) :
    Module.finrank F (twoBinKernel v u q long) ≤ ell-tailCut v long := by
  have hb := LinearMap.finrank_le_finrank_of_injective (tailMap_injective v u hq hu long hh)
  simpa [Module.finrank_pi_fintype] using hb

#print axioms twoBinKernel_specs
#print axioms tailMap_injective
#print axioms twoBinKernel_finrank_le
end
end RectangularH3.FirstAxes.SixOne
