import SplitSpine42
import SplitCut42

/-! The common two-donor law has no copies of inactive secondary
variables. The same law represents all three recipients before and after
restoring the columns of their own third factors. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
variable {h m r l c b : ℕ}
abbrev Team (m b : ℕ) := Fin m → Vec b
variable (T : Fin r → ℂ) (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (y : Team m b) (Y : Team r b) (B : Team h b)
    (z : Team m l) (W : Team r l) (Z : Team h l)

def Law : Prop :=
  ∀ (f g : Team l b) (A : Team m b) (M : ↥S → Vec b),
    (∀ r i, read (Y i) (f r)+T i*read (Y i) (g r)=0) →
    (∀ i, sample (z i) (y i) f=0) →
    (∀ i, sample (z i) (y i) g=0) →
    (∀ i j,D i j * sample (z i) (y j) f=read (y j) (A i)) →
    (∀ i, sample (Z i) (B i) f=0 ∧ sample (Z i) (B i) g=0) →
    (∀ (i : ↥S) j, E i.val j * sample (Z i.val) (B j) f=read (B j) (M i)) →
    (∀ i p, sample (W i) p f=0 ∧ sample (W i) p g=0) →
    f=0 ∧ g=0 ∧ A=0 ∧ M=0

theorem expand (e : Fin r ⊕ Fin l ≃ Fin c)
    (H : Law T D S E y Y B z 0 Z) :
    Law T D S E y Y B (fun i => push e (z i))
      (fun j => axis (e (.inl j))) (fun i => push e (Z i)) := by
  intro f g A M h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨hf,hg,ha,hm⟩ := H (fun r => f (e (.inr r))) (fun r => g (e (.inr r))) A M
    (fun r => h₁ _) (fun i => (pushed e (z i) _ _).symm.trans (h₂ i))
    (fun i => (pushed e (z i) _ _).symm.trans (h₃ i))
    (fun i j => by rw [←pushed,h₄])
    (fun i => by rw [←pushed,←pushed];exact h₅ i)
    (fun i j => by rw [←pushed,h₆]) (by intros;simp [sample])
  have kill (F : Team c b) (h₁ : (fun r => F (e (.inr r)))=0)
      (h₀ : ∀ i p, sample (axis (e (.inl i))) p F=0) : F=0 := by
    funext a
    obtain ⟨i|r,rfl⟩ := e.surjective a
    · funext q
      exact (eval_axis q _).symm.trans ((sample_axis _ _ _).symm.trans (h₀ i (axis q)))
    exact congrFun h₁ r
  exact ⟨kill f hf (fun i p => (h₇ i p).1),kill g hg (fun i p => (h₇ i p).2),ha,hm⟩

def pulses (s : Fin h → ℂ) : Rate h := fun i j => s j+s i

theorem from_direction {t : Fin m → ℂ} {u : ℕ}
    (H : Orbit.Direction t T u z y Y B Z) :
    Law T (cuts t u) ∅ 0 y Y B z 0 Z := by
  intro f g A M h₁ h₂ h₃ h₄ h₅ _ _
  obtain ⟨hf,hg,ha⟩ := H f g A h₁ h₂ h₃ h₄ h₅
  exact ⟨hf,hg,ha,funext fun i => False.elim (Finset.notMem_empty i.val i.property)⟩

theorem from_cut {t : Fin m → ℂ} {u : ℕ} {R : Finset (Fin m)}
    (H : Cut R t T u z y Y B Z) :
    Law T (muted t u R) ∅ 0 y Y B z 0 Z := by
  intro f g A M h₁ h₂ h₃ h₄ h₅ _ _
  obtain ⟨hf,hg,ha⟩ := H f g A h₁ h₂ h₃ (fun i j => by
    simpa only [muted,ite_mul,zero_mul] using h₄ i j) h₅
  exact ⟨hf,hg,ha,funext fun i => False.elim (Finset.notMem_empty i.val i.property)⟩

variable {d s n : ℕ} (ρ : Fin d ⊕ Fin s ⊕ Fin n ≃ Fin h)

def marked : Finset (Fin h) := Finset.univ.image (fun i => ρ (.inr (.inl i)))

theorem marked_card : (marked ρ).card=s := by
  have hi : Function.Injective (fun i : Fin s => ρ (.inr (.inl i))) := by
    intro i j hij
    exact Sum.inl.inj (Sum.inr.inj (ρ.injective hij))
  rw [marked,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

def spikes (i : Fin h) : ℂ := (ρ.symm i).elim (fun _ => 1) (fun _ => 0)

theorem from_body {V : Rate m}
    (e : Fin b ≃ Fin s ⊕ Fin n)
    (H : Body ρ T V z y Y B Z)
    (hB : Submodule.span ℂ (Set.range (fun j => B (baseLabel ρ e j)))=⊤) :
    Law T V (marked ρ) (pulses (spikes ρ)) y Y B z 0 Z := by
  intro f g A M h₁ h₂ h₃ h₄ h₅ h₆ _
  have h₀ (i : ↥(marked ρ)) : spikes ρ i.val=0 := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
    rw [←hj]
    simp [spikes]
  have hM : M=0 := by
    funext i
    apply read_span _ hB
    intro j
    rw [←h₆,pulses,h₀ i]
    simp [spikes,baseLabel]
  have hX (i : Fin s) (j : Fin d) :
      sample (Z (ρ (.inr (.inl i)))) (B (ρ (.inl j))) f=0 := by
    let a : ↥(marked ρ) := ⟨ρ (.inr (.inl i)),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    simpa [pulses,spikes,a,hM,read] using h₆ a (ρ (.inl j))
  obtain ⟨hf,hg,ha⟩ := H f g A h₁ h₂ h₃ h₄ h₅ hX
  exact ⟨hf,hg,ha,hM⟩

#print axioms expand
#print axioms from_direction
#print axioms from_cut
#print axioms marked_card
#print axioms from_body
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split

/-! One linear map for all three tests. The third chart remains an
honest affine space, with the own-factor zero equations retained. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
variable {h m r l b : ℕ}
variable (T : Fin r → ℂ) (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (y : Team m b) (Y : Team r b) (B : Team h b)
    (z : Team m l) (W : Team r l) (Z : Team h l)

abbrev Frame (m l b : ℕ) (S : Finset (Fin h)) :=
  Input l m (Fin b) × (↥S → Vec b)

abbrev View (m r l b : ℕ) (S : Finset (Fin h)) :=
  (Rows l m r → ℂ) × (Fin h → ℂ × ℂ) × (↥S × Fin h → ℂ) × (Fin r × Vec b → ℂ × ℂ)

def lawMap : Frame m l b S →ₗ[ℂ] View m r l b S :=
  let p := LinearMap.fst ℂ (Input l m (Fin b)) (↥S → Vec b)
  let q := LinearMap.snd ℂ (Input l m (Fin b)) (↥S → Vec b)
  ((primary T D y Y z).comp p).prod
    ((LinearMap.pi fun i => ((row0 (Z i) (B i)).prod (row1 (Z i) (B i))).comp p).prod
    ((LinearMap.pi fun a : ↥S × Fin h =>
      E a.1.val a.2 • ((row0 (Z a.1.val) (B a.2)).comp p) -
        (rd (B a.2)).comp ((LinearMap.proj a.1).comp q)).prod
     (LinearMap.pi fun i : Fin r × Vec b => ((row0 (W i.1) i.2).prod (row1 (W i.1) i.2)).comp p)))

theorem lawMap_eq : Law T D S E y Y B z W Z ↔
    ∀ v,lawMap T D S E y Y B z W Z v=0 → v=0 := by
  constructor
  · intro H v hv
    obtain ⟨hr,hf,hg,ha⟩ := (primary_eq _ _ _ _ _ _).mp (congrArg Prod.fst hv)
    have hb := congrArg Prod.fst (congrArg Prod.snd hv)
    have hm := congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd hv))
    have hw := congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hv))
    obtain ⟨h₀,h₁,h₂,h₃⟩ := H _ _ _ v.2 hr hf hg ha
      (fun i => ⟨(row0_eval _ _ _).symm.trans (congrArg Prod.fst (congrFun hb i)),
        (row1_eval _ _ _).symm.trans (congrArg Prod.snd (congrFun hb i))⟩)
      (fun i j => by simpa [lawMap,row0_eval,rd_apply,sub_eq_zero] using congrFun hm (i,j))
      (fun i p => ⟨(row0_eval _ _ _).symm.trans (congrArg Prod.fst (congrFun hw (i,p))),
        (row1_eval _ _ _).symm.trans (congrArg Prod.snd (congrFun hw (i,p)))⟩)
    refine Prod.ext ?_ h₃
    funext a
    rcases a with ⟨r|r|i,p⟩
    · exact congrFun (congrFun h₀ r) p
    · exact congrFun (congrFun h₁ r) p
    · exact congrFun (congrFun h₂ i) p
  · intro H f g A M hr hf hg ha hb hm hw
    have hv : lawMap T D S E y Y B z W Z (join f g A,M)=0 := by
      refine Prod.ext ((primary_eq _ _ _ _ _ _).mpr ⟨hr,hf,hg,ha⟩)
        (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext i
        exact Prod.ext ((row0_eval _ _ _).trans (hb i).1) ((row1_eval _ _ _).trans (hb i).2)
      · funext ⟨i,j⟩
        have hp : part0 (join f g A)=f := rfl
        simpa [lawMap,row0_eval,rd_apply,sub_eq_zero,hp] using hm i j
      funext ⟨i,p⟩
      exact Prod.ext ((row0_eval _ _ _).trans (hw i p).1) ((row1_eval _ _ _).trans (hw i p).2)
    have e := H _ hv
    have h := congrArg Prod.fst e
    exact ⟨funext fun r => funext fun p => congrFun h (.inl r,p),
      funext fun r => funext fun p => congrFun h (.inr (.inl r),p),
      funext fun i => funext fun p => congrFun h (.inr (.inr i),p),congrArg Prod.snd e⟩

theorem law_regular : Regular (fun x => Law T D S (pulses x) y Y B z W Z) := by
  have HH : Regular (fun x => ∀ v,lawMap T D S (pulses x) y Y B z W Z v=0 → v=0) := by
    apply incl_open
    intro x x' e v
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [lawMap]
    · simp [lawMap]
    · funext a
      simp [lawMap,pulses,line]
      ring
    simp [lawMap]
  intro x x' hx
  exact (HH x x' ((lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hx)).mono
    fun _ hh => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mpr hh

#print axioms lawMap_eq
#print axioms law_regular
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
