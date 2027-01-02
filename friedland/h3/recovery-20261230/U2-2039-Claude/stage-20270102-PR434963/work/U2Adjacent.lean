import U2Intrinsic
namespace RectangularH3.U2Jan.Interpolate
open Module Submodule Matrix Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c r : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a}
variable {s : Shape H blk nxt A B tag pt p q toG}

def zone (blk : I → Fin a) (nxt : Fin a → Fin a) (u : I) : Finset I :=
  univ.filter fun i => blk i=blk u ∨ blk i=nxt (blk u)

/-- Zero rows of a right inverse allow the corresponding point vectors to be
    prescribed freely, by subtracting the relation errors. -/
theorem prescribe (u : I) (L : Matrix H I ℂ) (W : Matrix I H ℂ)
    (ok : Fits s L 1) (rw0 : L*W=1) (f : Fin b → I)
    (inj : Function.Injective f) (atPlace : ∀ j, f j ∈ zone blk nxt u)
    (nul : ∀ j h, W (f j) h=0) : ∃ m : Model s b, full187 blk nxt u m.D := by
  let X : Matrix I (Fin b) ℂ := Matrix.of (Function.extend f (fun j => Pi.single j 1) 0)
  let Y := X-W*(L*X)
  have ker : L*Y=0 := by rw [show Y=X-W*(L*X) from rfl,Matrix.mul_sub,←Matrix.mul_assoc,rw0,Matrix.one_mul,sub_self]
  have vals (j : Fin b) : Y (f j) = Pi.single j 1 := by
    funext k
    simp [Y,X,Matrix.mul_apply,nul,inj.extend_apply]
  refine ⟨⟨L,W,Y,ok,rw0,ker⟩,?_⟩
  let V := block190 blk Y (blk u) ⊔ block190 blk Y (nxt (blk u))
  change V=⊤
  have basic (j : Fin b) : Pi.single j (1:ℂ) ∈ V := by
    rw [←vals]
    have ht := (Finset.mem_filter.mp (atPlace j)).2
    rcases ht with h|h
    · exact (le_sup_left : block190 blk Y (blk u) ≤ V) (subset_span ⟨f j,h,rfl⟩)
    exact (le_sup_right : block190 blk Y (nxt (blk u)) ≤ V) (subset_span ⟨f j,h,rfl⟩)
  apply top_unique
  intro v _
  have eq : ∑ j, v j • Pi.single j (1:ℂ)=v := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  exact eq ▸ V.sum_mem (fun j _ => V.smul_mem (v j) (basic j))

/-- A destination coordinate for each relation and dual vectors supported
    in their source blocks. No orthogonality of different source blocks
    inside the physical second factor is assumed. -/
structure Slots (w : Scheme s) where
  dest : H ↪ I
  src : H → Fin a
  dual : H → I → ℂ
  block : ∀ h, blk (dest h)=w.target h
  empty : ∀ h k, w.mark h (dest k)=0
  zero : ∀ h k, dual h (dest k)=0
  support : ∀ h i, blk i≠src h → dual h i=0
  pair : ∀ h k, ∑ i, w.mark h i * dual k i = if h=k then 1 else 0

variable {w : Scheme s} (d : Slots w)
def both (u : I) : Finset H :=
  univ.filter fun h => d.dest h ∈ zone blk nxt u ∧ (d.src h=blk u ∨ d.src h=nxt (blk u))

theorem adjacent (u : I) (count : b+(both d u).card ≤ (zone blk nxt u).card) :
    ∃ m : Model s b, full187 blk nxt u m.D := by
  let R := zone blk nxt u
  let S := (both d u).image d.dest
  have sub : S⊆R := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2.1
  have size : b≤(R \ S).card := by
    have t := card_sdiff_add_card_eq_card sub
    have sc : S.card≤(both d u).card := card_image_le
    unfold R at *
    omega
  let f : Fin b → I := fun j => (R \ S).equivFin.symm (Fin.castLE size j)
  have inj : Function.Injective f := fun j k eq =>
    Fin.castLE_injective size ((R \ S).equivFin.symm.injective (Subtype.ext eq))
  have stay (j : Fin b) : f j∈R ∧ f j∉S := mem_sdiff.mp ((R \ S).equivFin.symm (Fin.castLE size j)).property
  let L : Matrix H I ℂ := Matrix.of fun h i => w.mark h i - (if d.dest h=i then 1 else 0)
  let out (h : H) := d.src h=blk u ∨ d.src h=nxt (blk u)
  let W : Matrix I H ℂ := Matrix.of fun i h =>
    if out h then (if d.dest h=i then -1 else 0) else d.dual h i
  have fits : Fits s L 1 := by
    have atRow (h : H) (g : Fin a) (t : I → ℂ) (he : w.target h=g ∧ w.mark h=t)
        (i : I) (ne : blk i≠g) : L h i=1*t i := by
      have dif : d.dest h≠i := fun e => ne (e ▸ (d.block h).trans he.1)
      simp [L,dif,he.2]
    exact ⟨fun k => atRow _ _ _ (w.plus k),fun k t g ne e => atRow _ _ _ (w.minus k t g ne e)⟩
  have inv : L*W=1 := by
    ext h k
    by_cases h0 : out k
    · simp [Matrix.mul_apply,L,W,h0,mul_ite,d.empty,Matrix.one_apply]
    simp only [Matrix.mul_apply,L,W,Matrix.of_apply,if_neg h0,sub_mul,Finset.sum_sub_distrib,d.pair]
    simp [ite_mul,d.zero,Matrix.one_apply]
  apply prescribe u L W fits inv f inj (fun j => (stay j).1)
  intro j h
  by_cases h0 : out h
  · have ne : d.dest h≠f j := by
      intro e
      have m : h∈both d u := mem_filter.mpr ⟨mem_univ _,e.symm ▸ (stay j).1,h0⟩
      exact (stay j).2 (mem_image.mpr ⟨h,m,e⟩)
    simp [W,h0,ne]
  have sub0 : blk (f j)≠d.src h := by
    intro eq
    apply h0
    unfold out
    rw [←eq]
    exact (mem_filter.mp (stay j).1).2
  simp [W,h0,d.support h _ sub0]

/-- The wide tests for every adjacent pair follow from a single set of
    incidence slots. The local projected tests still use their own data. -/
theorem adjacent_grid [Fintype K] {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ha : 0<a) (cnt : Fintype.card I=r)
    (count : ∀ u, b+(both d u).card ≤ (zone blk nxt u).card)
    (localRank : ∀ g, Physical s E b c g) : GridSpan a b c r := by
  have all := Often.all (fun g => generic_physical s E g (localRank g))
  obtain ⟨x,hx,hy⟩ := ((Glue.distinct blk tag).both all).get
  exact grid s ha cnt (Glue.U x) (Glue.V x) hx (fun u => adjacent d u (count u)) hy

#print axioms adjacent_grid
#print axioms prescribe
#print axioms adjacent
end
end RectangularH3.U2Jan.Interpolate
