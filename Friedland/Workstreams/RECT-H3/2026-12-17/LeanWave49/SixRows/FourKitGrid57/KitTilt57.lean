import KitRecover57

/-! One common scalar tilt turns both mixed differentials into actual
tangent-arm consequences. There are m+n+h labels, not m+n+h+s+t. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open OneSided
open RectangularH3.Four.Bins.Shape.Opposite.Asym.Many (coordMap coord_inj)
variable {a b c m n h l K D s t w r : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c) (e δ f γ : ℂ)
    (A₀ A₁ B₀ B₁ H₀ H₁ : Vec a) (η : ℂ) (F : Cube a b c)

def Tilted : Prop :=
  Annihilates F (tilted A₀ A₁ B₀ q.tA q.a η) y.1 Z.1 ∧
  Annihilates F (jet B₀ B₁ A₀ H₀ q.tB q.b f⁻¹ η) y.2.1 (sendB q ρ p Z (f*γ)) ∧
  Annihilates F (jet H₀ H₁ B₀ A₀ q.tH q.k e⁻¹ η) y.2.2 (sendH q p Z (e*δ))

abbrev Account (a c : ℕ) (y : Trip m n h b) :=
  (Shell m a b c × Window y.1) × (Shell n a b c × Window y.2.1) ×
    (Shell h a b c × Window y.2.2)

def charge : Cube a b c →ₗ[ℂ] Account a c y :=
  let W := sendH q p Z (e*δ)
  let V := sendB q ρ p Z (f*γ)
  (augmented A₀ A₁ B₀ q.tA q.a y.1 Z.1 η).prod
    (((rays B₀ B₁ A₀ H₀ q.tB q.b y.2.1 V f⁻¹ η).prod
       (combined A₀ H₀ q.tB q.b y.2.1 V f⁻¹)).prod
      ((rays H₀ H₁ B₀ A₀ q.tH q.k y.2.2 W e⁻¹ η).prod
        (combined B₀ A₀ q.tH q.k y.2.2 W e⁻¹)))

theorem at_rest (h₀ : charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ 0 F=0) :
    Level q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ F := by
  let W := sendH q p Z (e*δ)
  let V := sendB q ρ p Z (f*γ)
  have hA := (aug_iff A₀ A₁ B₀ q.tA q.a y.1 Z.1 0 F).mp (congrArg Prod.fst h₀)
  have hB := (rays_iff B₀ B₁ A₀ H₀ q.tB q.b y.2.1 V f⁻¹ 0 F).mp
    (congrArg (fun x => x.2.1.1) h₀)
  have hN := (combined_iff A₀ H₀ q.tB q.b y.2.1 V f⁻¹ F).mp
    (congrArg (fun x => x.2.1.2) h₀)
  have hH := (rays_iff H₀ H₁ B₀ A₀ q.tH q.k y.2.2 W e⁻¹ 0 F).mp
    (congrArg (fun x => x.2.2.1) h₀)
  have hM := (combined_iff B₀ A₀ q.tH q.k y.2.2 W e⁻¹ F).mp
    (congrArg (fun x => x.2.2.2) h₀)
  have hb : jet B₀ B₁ A₀ H₀ q.tB q.b f⁻¹ 0=(fun i => B₀+q.tB i • B₁) := by
    funext i;simp [jet]
  have hh : jet H₀ H₁ B₀ A₀ q.tH q.k e⁻¹ 0=(fun i => H₀+q.tH i • H₁) := by
    funext i;simp [jet]
  rw [hb] at hB
  rw [hh] at hH
  exact ⟨straight F _ _ _ _ _ _ _ hA.1,hB,hH,hA.2,hN,hM⟩

theorem on_tilt (hη : η≠0) (ht : Tilted q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ η F) :
    charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ η F=0 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · exact (aug_iff A₀ A₁ B₀ q.tA q.a y.1 Z.1 η F).mpr
      ⟨ht.1,extra_honest F _ _ _ _ _ _ _ η hη q.iA ht.1⟩
  · exact (rays_iff _ _ _ _ _ _ _ _ _ _ _).mpr ht.2.1
  · exact (combined_iff _ _ _ _ _ _ _ _).mpr (genuine _ _ _ _ _ _ _ _ _ _ _ hη q.iB ht.2.1)
  · exact (rays_iff _ _ _ _ _ _ _ _ _ _ _).mpr ht.2.2
  exact (combined_iff _ _ _ _ _ _ _ _).mpr (genuine _ _ _ _ _ _ _ _ _ _ _ hη q.iH ht.2.2)

theorem charge_affine :
    charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ 0 F+
    η • ((charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ 1-
      charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ 0) F)=
    charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ η F := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · exact aug_affine A₀ A₁ B₀ q.tA q.a y.1 Z.1 η F
  · exact rays_affine _ _ _ _ _ _ _ _ _ _ _
  · simp [charge]
  · exact rays_affine _ _ _ _ _ _ _ _ _ _ _
  simp [charge]

theorem both_jets
    (H : ∀ G : Cube a b c,Level q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ G → G=0) :
    ∃ η : ℂ,η≠0 ∧ ∀ G : Cube a b c,Tilted q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ η G → G=0 := by
  let L := charge q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁
  have hL (G) (hg : L 0 G=0) : G=0 := H G
    (at_rest q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ G hg)
  obtain ⟨s,hs,hsL⟩ := OneSided.Many.Symmetric.pencil (I:=Fin a × Fin b × Fin c)
    (V:=Cube a b c) (W:=Account a c y)
    (coordMap (a:=a) (b:=b) (c:=c)) coord_inj (L 0) (L 1-L 0) hL
  exact ⟨s,hs,fun G hg => hsL G ((charge_affine q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ s G).trans
    (on_tilt q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ s G hs hg))⟩

theorem discharge (hm : 0<m) (hn : 0<n) (hh : 0<h) (hA : LowA q ρ p y Z 0)
    (hB : LowB q ρ p y Z 0 0) (hH : High q p y Z 1) : GridSpan 6 b c (m+(n+h)) := by
  let E := fun i : Fin 6 => pAxis i
  obtain ⟨e,δ,f,γ,he,hδ,hf,hγ,hC⟩ := live q ρ p y Z hA hB hH
  have h₀ (F : Cube 6 b c)
      (hk : Level q ρ p y Z e δ f γ (E 0) (E 1) (E 2) (E 3) (E 4) (E 5) F) : F=0 := by
    apply coord_inj
    rw [map_zero]
    funext r
    rcases r with ⟨i,j,k⟩
    obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,h₄,h₅⟩ :=
      recovered q ρ p y Z e δ f γ (E 0) (E 1) (E 2) (E 3) (E 4) (E 5) F hm hn hh
        he hδ hf hγ hA hB hH hC hk (pAxis j) (pAxis k)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  obtain ⟨η,_,hη⟩ := both_jets q ρ p y Z e δ f γ (E 0) (E 1) (E 2) (E 3) (E 4) (E 5) h₀
  have hr : Fintype.card (Fin m ⊕ Fin n ⊕ Fin h)=m+(n+h) := by simp
  refine Twin.transported_grid (Fintype.card_fin b) (Fintype.card_fin c) hr
    (Sum.elim (tilted (E 0) (E 1) (E 2) q.tA q.a η)
      (Sum.elim (jet (E 2) (E 3) (E 0) (E 4) q.tB q.b f⁻¹ η)
        (jet (E 4) (E 5) (E 2) (E 0) q.tH q.k e⁻¹ η)))
    (Sum.elim y.1 (Sum.elim y.2.1 y.2.2))
    (Sum.elim Z.1 (Sum.elim (sendB q ρ p Z (f*γ)) (sendH q p Z (e*δ)))) ?_
  intro F hf'
  exact hη F
    ⟨⟨fun i => hf'.armA (.inl i),fun i => hf'.armB (.inl i),fun i => hf'.armC (.inl i)⟩,
      ⟨fun i => hf'.armA (.inr (.inl i)),fun i => hf'.armB (.inr (.inl i)),
        fun i => hf'.armC (.inr (.inl i))⟩,
      ⟨fun i => hf'.armA (.inr (.inr i)),fun i => hf'.armB (.inr (.inr i)),
        fun i => hf'.armC (.inr (.inr i))⟩⟩

#print axioms at_rest
#print axioms on_tilt
#print axioms charge_affine
#print axioms both_jets
#print axioms discharge


end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
