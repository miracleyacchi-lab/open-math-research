import PairFibers32
import PairColumns32

/-! A single linear specialization of an entire indexed collection of
rank-one evaluation tests. The number of tests need not be square. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Shape (test added scaled)
variable {k l : ℕ} {I : Type*} (z : I → Fin l → ℂ) (M N : I → Fin k → ℂ)

def Separable : Prop :=
  ∀ v : Cell k l → ℂ, (∀ i, test (z i) (M i) v=0) → v=0

theorem stable (h : Separable z M) :
    ∃ ε : ℂ, ε≠0 ∧ Separable z (fun i p => M i p + ε * N i p) := by
  let A : (Cell k l → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi (fun i => test (z i) (M i))
  let B : (Cell k l → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi (fun i => test (z i) (N i))
  have ha (v) (hv : A v=0) : v=0 := h v (fun i => congrFun hv i)
  obtain ⟨ε,hε,he⟩ := OneSided.Many.Symmetric.pencil (I:=Cell k l)
    LinearMap.id (fun _ _ h => h) A B ha
  refine ⟨ε,hε,fun v hv => he v ?_⟩
  funext i
  exact (added _ _ _ _ _).symm.trans (hv i)

theorem amplify (h : Separable z M) (w : I → ℂ) (hw : ∀ i,w i≠0) :
    Separable z (fun i p => w i * M i p) := by
  intro v hv
  apply h v
  intro i
  have hi := hv i
  rw [scaled] at hi
  exact (mul_eq_zero.mp hi).resolve_left (hw i)

theorem sparse_noise (h : Separable z M) (noise : I → Prop)
    [DecidablePred noise] :
    ∃ ε : ℂ, ε≠0 ∧ Separable z (fun i p => if noise i then M i p + ε * N i p else M i p) := by
  obtain ⟨ε,hε,hs⟩ := stable z M (fun i => if noise i then N i else 0) h
  refine ⟨ε,hε,?_⟩
  have he : (fun i p => if noise i then M i p + ε * N i p else M i p) =
      (fun i p => M i p + ε * (if noise i then N i else 0) p) := by
    funext i p
    by_cases hi : noise i <;> simp [hi]
  rw [he]
  exact hs

#print axioms stable
#print axioms amplify
#print axioms sparse_noise
end
end RectangularH3.Four.Bins.PairData

/-! Realize the simultaneous projected evaluations for a paired stratum,
including the designated extra tests. Apply first the monomial scale and
then perturb only the indicated partner direct rows. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
open Shape (test)
variable {k l m D δ : ℕ} {I : Type*} (H : PairData k l m D δ)

abbrev Slots (I : Type*) (D δ : ℕ) := ((Fin D ⊕ Bool) × I) ⊕ Fin δ

def ind : Fin D ⊕ Bool → ℕ
  | .inl j => j.val
  | .inr false => D
  | .inr true => D+1

def last (p : Fin k) : ℂ := if p.val+1=k then 1 else 0

variable (idx : I → Fin (m-δ)) (rep : Fin δ → I)
    (t : Fin (m-δ) → ℂ) (z : I → Fin l → ℂ)

def rowZ : Slots I D δ → Fin l → ℂ
  | .inl (_,i) => z i
  | .inr s => z (rep s)

def model (k l m : ℕ) {M : ℕ} (σ : I → Fin M) (s : Fin M → ℂ) : Slots I D δ → Fin k → ℂ
  | .inl (j,i) => value m l (ind j) (s (σ i))
  | .inr _ => last

def projected (A B : Fin k → H.Seat → ℂ) : Slots I D δ → Fin k → ℂ
  | .inl (.inl j,i) => fun p => H.derivative t j (t (idx i)) (A p) (B p)
  | .inl (.inr false,i) => fun p => Shape.read (H.middle t (idx i)) (A p)
  | .inl (.inr true,i) => fun p => Shape.read (H.middle t (idx i)) (B p)
  | .inr _ => last

def sound (k l m D : ℕ) {M : ℕ} (σ : I → Fin M) (rep : Fin δ → I) (s : Fin M → ℂ)
    (z : I → Fin l → ℂ) : Prop :=
  Separable (rowZ (D:=D) rep z) (model k l m σ s)

variable [NeZero (m-δ)]

def directScale : Slots I D δ → ℂ
  | .inl (.inr _,i) => col t (idx i) 0
  | _ => 1

def leak (A B : Fin k → H.Seat → ℂ) : Slots I D δ → Fin k → ℂ
  | .inl (.inr false,i) => fun p => Shape.read (H.middle t (idx i)) (A p)
  | .inl (.inr true,i) => fun p => Shape.read (H.middle t (idx i)) (B p)
  | _ => 0

def signalScale (r : ℂ) : Slots I D δ → ℂ
  | .inl (.inl j,i) => r * t (idx i)^offset m l j.val
  | _ => 1

theorem activate (hi : Function.Injective t) (hn : ∀ i,t i≠0)
    (h : sound k l m D idx rep t z) :
    ∃ A B : Fin k → H.Seat → ℂ, Separable (rowZ rep z) (H.projected idx t A B) := by
  obtain ⟨A,B,hAB⟩ := H.realize t hi
  have hd : ∀ i : Slots I D δ, directScale (m:=m) (δ:=δ) idx t i≠0 := by
    rintro (⟨j|j,i⟩|s)
    · exact one_ne_zero
    · exact origin_ne t hi _
    · exact one_ne_zero
  have hs := amplify (rowZ (D:=D) rep z) (model k l m idx t) h _ hd
  obtain ⟨r,hr,hr'⟩ := stable _ _ (H.leak idx t A B) hs
  have hu : ∀ i : Slots I D δ, signalScale (m:=m) (δ:=δ) (l:=l) idx t r i≠0 := by
    rintro (⟨j|j,i⟩|s)
    · exact mul_ne_zero hr (pow_ne_zero _ (hn _))
    · exact one_ne_zero
    · exact one_ne_zero
  have hz := amplify _ _ hr' _ hu
  refine ⟨fun p => H.arm t D p + r • A p,fun p => H.arm t (D+1) p + r • B p,?_⟩
  have hread (i : Fin (m-δ)) (j : ℕ) (hj : j<D+2) (p : Fin k) (C : H.Seat → ℂ) :
      Shape.read (H.middle t i) (H.arm t j p + r • C) =
        col t i 0 * value m l j (t i) p + r * Shape.read (H.middle t i) C := by
    rw [←H.direct_eval t hi j hj]
    simp only [Shape.read,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have he : H.projected idx t (fun p => H.arm t D p+r • A p)
      (fun p => H.arm t (D+1) p+r • B p) =
      (fun i p => signalScale (m:=m) (δ:=δ) (l:=l) idx t r i *
        (directScale (m:=m) (δ:=δ) idx t i * model k l m idx t i p + r*H.leak idx t A B i p)) := by
    funext i p
    rcases i with (⟨j|j,i⟩|s)
    · simp [projected,signalScale,directScale,model,leak,ind,hAB]
    · cases j <;> simp [projected,signalScale,directScale,model,leak,ind,
        hread _ D (by omega),hread _ (D+1) (by omega)]
    · simp [projected,signalScale,directScale,model,leak]
  rw [he]
  exact hz

#print axioms activate
end
end RectangularH3.Four.Bins.PairData

/-! Give all partner factors actual prescribed coordinates, using one
shared nonzero tail scale. The omitted comparison has one scalar error
per partner; treating this error as a free unknown retains openness. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
open Shape (test added)
variable {k l m D δ : ℕ} (H : PairData k l m D δ)

abbrev Group (m δ : ℕ) := Fin (m-δ) ⊕ Fin δ

variable (τ : Fin δ → Fin (m-δ)) (t : Fin (m-δ) → ℂ)
    (z : Group m δ → Fin l → ℂ)
    (A B : Fin k → H.Seat → ℂ) (U V : Fin δ → Fin k → ℂ)

def reg (i : Fin (m-δ)) (p : Fin k) := Shape.read (H.middle t i) (A p)

def pulseRow (j : Fin D) (i : Fin (m-δ)) (p : Fin k) :=
  H.derivative t j (t i) (A p) (B p)

def twin (τ : Fin δ → Fin (m-δ)) (s : Fin δ) : Group m δ := .inl (τ s)

/-- The two actual partner entries are U,V. No equations at the repeated
slope have been invented: a free scalar β s occurs in the completed moment
rows. All four direct/collision rows are imposed as indicated. -/
def PartnerGate : Prop :=
  ∀ (x : Cell k l → ℂ) (β : Fin δ → ℂ),
    (∀ i, test (z (.inl i)) (H.reg t A i) x=0) →
    (∀ i, test (z (.inl i)) (H.reg t B i) x=0) →
    (∀ s, test (z (.inr s)) (U s) x=0) →
    (∀ s, test (z (.inr s)) (V s) x=0) →
    (∀ s, test (z (twin τ s)) (V s) x=0) →
    (∀ s, test (z (.inr s)) (H.reg t B (τ s)) x=0) →
    (∀ j i, test (z (.inl i)) (H.pulseRow t A B j i) x=0) →
    (∀ j s, test (z (.inr s)) (H.pulseRow t A B j (τ s)) x=
      row t (H.marker j) (τ s) * β s) → x=0 ∧ β=0

def noise : Slots (Group m δ) D δ → Fin k → ℂ
  | .inl (.inr false, .inr _) => last
  | _ => 0

theorem prescribe (hn : ∀ i,t i≠0)
    (hs : Separable (rowZ (twin τ) z) (H.projected (Jet.index τ) t A B)) :
    ∃ U V : Fin δ → Fin k → ℂ, H.PartnerGate τ t z A B U V := by
  obtain ⟨ε,hε,hg⟩ := stable _ _ (noise (m:=m) (δ:=δ)) hs
  let j₀ : Fin D := ⟨0,by have hd := H.hd;have hd' := H.hd';omega⟩
  let U := fun s => H.pulseRow t A B j₀ (τ s)
  let V := fun s p => H.reg t A (τ s) p+ε*last p
  refine ⟨U,V,?_⟩
  intro x β ha hb hu hv hc hd hr hp
  have hβ : β=0 := by
    funext s
    have h₀ := hp j₀ s
    rw [show test (z (.inr s)) (H.pulseRow t A B j₀ (τ s)) x=0 from hu s] at h₀
    exact (mul_eq_zero.mp h₀.symm).resolve_left (show row t (H.marker j₀) (τ s)≠0 from
      pow_ne_zero _ (hn _))
  have htail (s : Fin δ) : test (z (twin τ s)) last x=0 := by
    have ht := hc s
    unfold V at ht
    rw [added,show test (z (twin τ s)) (H.reg t A (τ s)) x=0 from ha (τ s),zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left hε
  refine ⟨hg x ?_,hβ⟩
  rintro (⟨j|b,i|s⟩|s)
  · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
    exact hr j i
  · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
    have hz := hp j s
    rw [hβ,Pi.zero_apply,mul_zero] at hz
    exact hz
  · cases b
    · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
      exact ha i
    · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
      exact hb i
  · cases b
    · exact hv s
    · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
      exact hd s
  · simp only [noise,Pi.zero_apply,mul_zero,add_zero]
    exact htail s

theorem partner_solution [NeZero (m-δ)] (hi : Function.Injective t) (hn : ∀ i,t i≠0)
    (h : sound k l m D (Jet.index τ) (twin τ) t z) :
    ∃ (A B : Fin k → H.Seat → ℂ) (U V : Fin δ → Fin k → ℂ), H.PartnerGate τ t z A B U V := by
  obtain ⟨A,B,hAB⟩ := H.activate (Jet.index τ) (twin τ) t z hi hn h
  obtain ⟨U,V,hg⟩ := H.prescribe τ t z A B hn hAB
  exact ⟨A,B,U,V,hg⟩

#print axioms prescribe
#print axioms partner_solution
end
end RectangularH3.Four.Bins.PairData
