import ReadDonors

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments AlignedSingleProduct PoleRepairLift
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000

theorem extend_share {R S J : Type} [Fintype R] [Fintype S] [Fintype J]
    (f : R ↪ S) (hc : Fintype.card R + Fintype.card J=Fintype.card S) :
    ∃ e : R ⊕ J ≃ S,∀ o,e (.inl o)=f o := by
  classical
  have size : Fintype.card J = Fintype.card ↥(Set.range f)ᶜ := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective f.injective]
    omega
  let g := Fintype.equivOfCardEq size
  let v := Sum.elim f (fun j => (g j).val)
  have hi : Function.Injective v := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (f.injective h)
    · exact ((g j).property ⟨i,h⟩).elim
    · exact ((g i).property ⟨j,h.symm⟩).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rw [Fintype.card_sum,hc]⟩),fun _ => rfl⟩

variable {A G B D : Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
  [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
variable {J : A → Type} [∀ a,Fintype (J a)]
def positions (A G : Type) : Locations A G ≃ Nodes A G where
  toFun := Sum.elim (fun q => highNode q.1 q.2) (fun q => lowNode q.1 q.2)
  invFun
    | ⟨.inl a,i⟩ => .inl (a,i)
    | ⟨.inr g,i⟩ => .inr (g,i)
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl
  right_inv := by rintro ⟨_|_,_⟩ <;> rfl

omit [DecidableEq B] [DecidableEq D] in
theorem realize {E : Type} [Fintype E]
    (idx : ∀ a,J a ↪ Fin 5)
    (slots : Fintype.card A + (∑ a,Fintype.card (J a)) ≤ Fintype.card G*2)
    (cap : (∑ a,Fintype.card (J a)) + Fintype.card (TriangularRightChart.Nodes B D) ≤
        Fintype.card A*5 + Fintype.card G*2)
    (size : Fintype.card (TriangularRightChart.Nodes B D) + Fintype.card E =
        Fintype.card (Nodes A G))
    (g₀ : G) (p : G → ∀ a,Fin 2 ⊕ J a → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hi : Function.Injective u) (h0 : ∀ i,u i≠0)
    (y : TriangularRightChart.Nodes B D → ℂ) (hy : Function.Injective y) (hy0 : ∀ n,y n≠0)
    (ha : ∀ i o,y o≠u i) :
    RealizeLeft (B:=B) (D:=D) E (prescribed p) u y := by
  classical
  obtain ⟨w,s,hw,hw0,hp,hd,hs,hcan⟩ := fit_left (L:=G) idx (Function.Embedding.refl _)
    slots cap y hy hy0 u hi h0 (fun o i => ha i o)
  let x := xOf w
  let z := zOf w
  let r := nodes x z
  have hw' (n) : r n = w ((positions A G).symm n) := by
    rcases n with ⟨_|_,_⟩ <;> rfl
  have hr : Function.Injective r := by
    intro n m h
    rw [hw',hw'] at h
    exact (positions A G).symm.injective (hw h)
  have hr0 (n) : r n≠0 := by rw [hw'];exact hw0 _
  have hrp (i n) : r n≠u (.inl i) := by rw [hw'];exact hp _ _
  obtain ⟨e,he⟩ := extend_share (s.trans (positions A G).toEmbedding) size
  have hxy (o) : r (e (.inl o))=y o := by
    rw [hw',he]
    change w ((positions A G).symm ((positions A G) (s o)))=y o
    rw [Equiv.symm_apply_apply]
    exact (hs _ _).mpr ⟨o,rfl,rfl⟩
  let f : ∀ a,J a → Fin 5 := fun a => idx a
  refine ⟨e,r,directions f x z u,hr,hr0,hxy,?_,?_⟩
  · exact mixture_rule r (fun o => e (.inl o)) u (fun q => residue (x q.1) (f q.1 q.2))
      hrp (fun i o => by rw [hxy];exact ha i o)
  obtain ⟨Q,hQ,hopen⟩ := fit_sample f x z u hr hr0 hd g₀ hcan
  refine ⟨Q,hQ,?_⟩
  intro a ha'
  obtain ⟨V,hV,hstack,hfit⟩ := hopen _ ha'
  rw [eval_pinPoly] at hV hfit
  obtain ⟨H,hH,hread⟩ := prescribed_read f x z u hr hd a V hfit p
  refine ⟨pin (donorAt f) a,V,H,?_,hV,hstack,hH,hread⟩
  intro o g
  have hfree : ¬ donorAt f (e (.inl o)) := by
    rintro ⟨b,j,h⟩
    apply ha (.inr ⟨b,j⟩) o
    rw [← hxy,h]
    exact hd b j
  rw [pin,if_neg hfree]
#print axioms realize
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
