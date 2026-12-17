import FourierMainLiteral131
import FourierMainBaseline130
import FourierSiteSelection130
import MainOwnerParams131

/-! MF5 with actual owners in their chosen site. A full prospective list
is used only to show independence of the true owner sublist. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129 RectangularH3.Fourier130
noncomputable section

variable {O Tail : Type*} [Fintype O] [DecidableEq O] [AddCommGroup Tail] [Module ℂ Tail]
  {p q s : ℕ}

def siteClass : MainOwner O p s → Fin 2 ⊕ O
  | .inl _ => .inl 0
  | .inr (.inl _) => .inl 1
  | .inr (.inr t) => .inr t.1

def siteMark (lam eta : ℂ) (mu : O → ℂ) : Fin 2 ⊕ O → MainSpace O Tail
  | .inl k => if k = 0 then mainB lam else mainA eta
  | .inr o => embedOrdinary o (mu o)

theorem siteMark_independent {lam eta : ℂ} (mu : O → ℂ) (hlam : lam ≠ 0) (heta : eta ≠ 1) :
    LinearIndependent ℂ (siteMark (Tail := Tail) lam eta mu) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, siteMark,
    Fin.reduceEq, if_false] at hf
  obtain ⟨hB,hA,hO⟩ := assembled_owners_coefficients_zero mu (fun o => f (.inr o)) hlam heta hf
  rintro (i | o)
  · fin_cases i
    · exact hB
    · exact hA
  · exact congrFun hO o

omit [Fintype O] in
theorem siteMark_in_kernel {lam eta u : ℂ} (mu : O → ℂ) (heta : eta ≠ 1)
    (t : Fin 2 ⊕ O) : assembledColumn lam eta u mu (siteMark (Tail := Tail) lam eta mu t) = 0 := by
  obtain ⟨hB,hA,hO⟩ := assembled_owners (Tail := Tail) lam eta u mu heta
  rcases t with i|o
  · fin_cases i
    · exact LinearMap.mem_ker.mp hB
    · exact LinearMap.mem_ker.mp hA
  · exact LinearMap.mem_ker.mp (hO o)

def castSite (h : p ≤ q) : Fin p ↪ Fin q :=
  ⟨Fin.castLE h, fun _ _ e => Fin.ext (congrArg (fun j : Fin q => j.val) e)⟩

def castExtra (h : p ≤ q) : MainMarked p s ↪ Fin q :=
  (Function.Embedding.subtype _).trans (castSite h)

def mainSite (h : p ≤ q) : MainOwner O p s → Fin q
  | .inl k => castSite h k
  | .inr (.inl k) => castExtra h k
  | .inr (.inr k) => castSite h k.2

omit [Fintype O] [DecidableEq O] in
theorem mainSite_class_injective (h : p ≤ q) :
    Function.Injective (fun t : MainOwner O p s => (siteClass t,mainSite h t)) := by
  intro x y hE
  have hf := congrArg Prod.fst hE
  have hs := congrArg Prod.snd hE
  rcases x with (i|k|⟨o,i⟩) <;> rcases y with (j|l|⟨f,j⟩)
  · exact congrArg Sum.inl ((castSite h).injective hs)
  · simp [siteClass] at hf
  · simp [siteClass] at hf
  · simp [siteClass] at hf
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) ((castExtra h).injective hs)
  · simp [siteClass] at hf
  · simp [siteClass] at hf
  · simp [siteClass] at hf
  · have ho : o = f := Sum.inr.inj hf
    have hi : i = j := (castSite h).injective hs
    subst f
    subst j
    rfl

abbrev SiteOwners (col : MainOwner O p s → Fin q) (j : Fin q) := {t // col t = j}

theorem siteFamily_of_actual (col : MainOwner O p s → Fin q)
    (hcol : Function.Injective (fun t => (siteClass t,col t))) (j : Fin q)
    (xi : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (lam eta u : ℂ) (mu : O → ℂ) (hlam : lam ≠ 0) (heta : eta ≠ 1)
    (hB : ∀ k, col (.inl k) = j → xi^k.val = lam)
    (hA : ∀ k : MainMarked p s, col (.inr (.inl k)) = j → w k.val = eta)
    (hO : ∀ o k, col (.inr (.inr (o,k))) = j → v o k = mu o) :
    (LinearIndependent ℂ (fun t : SiteOwners col j => mainOwnerMark (Tail := Tail) xi w v t.val)) ∧
    (∀ t : SiteOwners col j, assembledColumn lam eta u mu (mainOwnerMark (Tail := Tail) xi w v t.val) = 0) := by
  let c : SiteOwners col j → Fin 2 ⊕ O := fun t => siteClass t.val
  have hc : Function.Injective c := by
    intro x y he
    exact Subtype.ext (hcol (Prod.ext he (x.property.trans y.property.symm)))
  have hg (t : SiteOwners col j) :
      mainOwnerMark (Tail := Tail) xi w v t.val = siteMark lam eta mu (c t) := by
    rcases t with ⟨(k | k | ⟨o,k⟩),hk⟩
    · simp [mainOwnerMark,siteMark,siteClass,c,hB k hk]
    · simp [mainOwnerMark,siteMark,siteClass,c,hA k hk]
    · simp [mainOwnerMark,siteMark,siteClass,c,hO o k hk]
  refine ⟨?_,fun t => (congrArg (assembledColumn lam eta u mu) (hg t)).trans
    (siteMark_in_kernel mu heta (c t))⟩
  have h := (siteMark_independent (Tail := Tail) mu hlam heta).comp c hc
  have he : (fun t : SiteOwners col j => mainOwnerMark (Tail := Tail) xi w v t.val) =
      siteMark lam eta mu ∘ c := funext hg
  rwa [he]

#print axioms siteMark_independent
#print axioms mainSite_class_injective
#print axioms siteFamily_of_actual
end
end RectangularH3.FortyEight.Fourier.Main
