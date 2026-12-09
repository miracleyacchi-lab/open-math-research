import ResearchVerification.Friedland.TripleSecantGeometry

/-! Finite projective charts for every unmarked nonzero direction
of the actual three-plane conormal. Combine the secant geometry
with the zero/one/two-equation charts to obtain the precise
direction-plus-lost-cell budget at most four. -/

namespace ResearchVerification.Friedland.TripleUnmarkedCharts

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def DisjointEndpoints (e f : Edge m) : Prop :=
  ∀ k,Endpoint e k → Endpoint f k → False

def sixVec (e f g : Edge m) : Fin 6 → Fin m :=
  ![e.val.1,e.val.2,f.val.1,f.val.2,g.val.1,g.val.2]

/-- The actual six distinct endpoints form an embedding. -/
def sixEmbedding (e f g : Edge m)
    (hef : DisjointEndpoints e f)
    (heg : DisjointEndpoints e g)
    (hfg : DisjointEndpoints f g) : Fin 6 ↪ Fin m where
  toFun := sixVec e f g
  inj' := by
    have h01 := ne_of_lt e.property
    have h23 := ne_of_lt f.property
    have h45 := ne_of_lt g.property
    have h02 : e.val.1 ≠ f.val.1 := fun h => hef _ (Or.inl rfl) (Or.inl h)
    have h03 : e.val.1 ≠ f.val.2 := fun h => hef _ (Or.inl rfl) (Or.inr h)
    have h12 : e.val.2 ≠ f.val.1 := fun h => hef _ (Or.inr rfl) (Or.inl h)
    have h13 : e.val.2 ≠ f.val.2 := fun h => hef _ (Or.inr rfl) (Or.inr h)
    have h04 : e.val.1 ≠ g.val.1 := fun h => heg _ (Or.inl rfl) (Or.inl h)
    have h05 : e.val.1 ≠ g.val.2 := fun h => heg _ (Or.inl rfl) (Or.inr h)
    have h14 : e.val.2 ≠ g.val.1 := fun h => heg _ (Or.inr rfl) (Or.inl h)
    have h15 : e.val.2 ≠ g.val.2 := fun h => heg _ (Or.inr rfl) (Or.inr h)
    have h24 : f.val.1 ≠ g.val.1 := fun h => hfg _ (Or.inl rfl) (Or.inl h)
    have h25 : f.val.1 ≠ g.val.2 := fun h => hfg _ (Or.inl rfl) (Or.inr h)
    have h34 : f.val.2 ≠ g.val.1 := fun h => hfg _ (Or.inr rfl) (Or.inl h)
    have h35 : f.val.2 ≠ g.val.2 := fun h => hfg _ (Or.inr rfl) (Or.inr h)
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [sixVec,eq_comm]

def Good (s t : Fin m → ℂ) : Prop :=
  Function.Injective s ∧
    (∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0) ∧
    (∀ e : Fin 6 ↪ Fin m,
      dot (line s t (e 4) (e 5))
        (cross (line s t (e 0) (e 1)) (line s t (e 2) (e 3))) ≠ 0)

theorem exists_good (m : ℕ) : ∃ s t : Fin m → ℂ,Good s t := by
  obtain ⟨s,hs,hdet⟩ := exists_generic_parabola m
  exact ⟨s,parabola s,hs,parabola_general s hs,hdet⟩

/-- At most two unordered lost secants for every unmarked
nonzero direction, including all exceptional directions. -/
theorem lost_edges_card (s t : Fin m → ℂ) (hg : Good s t)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x) :
    (lostEdges s t x).card ≤ 2 := by
  classical
  let E := lostEdges s t x
  change E.card ≤ 2
  by_contra! H
  have hpos : 0<E.card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
  have hpos' : 0<(E.erase e).card := by
    rw [Finset.card_erase_of_mem he]
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos'
  have hpos'' : 0<((E.erase e).erase f).card := by
    rw [Finset.card_erase_of_mem hf,Finset.card_erase_of_mem he]
    omega
  obtain ⟨g,hg'⟩ := Finset.card_pos.mp hpos''
  obtain ⟨hfe,hfE⟩ := Finset.mem_erase.mp hf
  obtain ⟨hgf,hgE'⟩ := Finset.mem_erase.mp hg'
  obtain ⟨hge,hgE⟩ := Finset.mem_erase.mp hgE'
  have h₁ := (mem_lostEdges s t x e).mp he
  have h₂ := (mem_lostEdges s t x f).mp hfE
  have h₃ := (mem_lostEdges s t x g).mp hgE
  let z := sixEmbedding e f g
    (lost_disjoint s t hg.1 hg.2.1 x hx hu e f (Ne.symm hfe) h₁ h₂)
    (lost_disjoint s t hg.1 hg.2.1 x hx hu e g (Ne.symm hge) h₁ h₃)
    (lost_disjoint s t hg.1 hg.2.1 x hx hu f g (Ne.symm hgf) h₂ h₃)
  exact no_three_disjoint s t z x hx (hg.2.2 z) h₁ h₂ h₃

abbrev Pattern (m : ℕ) :=
  Fin 3 ⊕ ((Edge m × Fin 3 × Fin 3) ⊕ (Edge m × Edge m × Fin 3))

def Param : Pattern m → Type
  | .inl i => FreeZero i
  | .inr (.inl (_,i,j)) => FreeOne i j
  | .inr (.inr _) => Fin 0

noncomputable instance (p : Pattern m) : Fintype (Param p) := by
  classical
  rcases p with i|⟨e,i,j⟩|⟨e,f,k⟩
  · exact inferInstanceAs (Fintype (FreeZero i))
  · exact inferInstanceAs (Fintype (FreeOne i j))
  · exact inferInstanceAs (Fintype (Fin 0))

noncomputable def chart (s t : Fin m → ℂ) (p : Pattern m) (l : Fin 3) :
    MvPolynomial (Param p) ℂ :=
  match p with
  | .inl i => zeroChart i l
  | .inr (.inl (e,i,j)) => oneChart (edgeLine s t e) i j l
  | .inr (.inr (e,f,k)) => twoChart (edgeLine s t e) (edgeLine s t f) k l

theorem zero_param_card (i : Fin 3) :
    Fintype.card (Param (m:=m) (.inl i))=2 := zero_card i

theorem one_param_card (e : Edge m) (i j : Fin 3) (h : i ≠ j) :
    Fintype.card (Param (.inr (.inl (e,i,j))))=1 := one_card i j h

theorem two_param_card (e f : Edge m) (k : Fin 3) :
    Fintype.card (Param (.inr (.inr (e,f,k))))=0 := Fintype.card_fin 0

/-- Cover ALL unmarked projective directions with a finite
family of actual polynomial charts. The extra free tensor cells
and the direction parameters total at most four. -/
theorem covers (s t : Fin m → ℂ) (hg : Good s t)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x) :
    ∃ (p : Pattern m) (u : Param p → ℂ) (c : ℂ),
      c ≠ 0 ∧ (∀ l,eval u (chart s t p l)=x l/c) ∧
      Fintype.card (Param p)+(lostCells s t x).card ≤ 4 := by
  classical
  let E := lostEdges s t x
  have hE : E.card ≤ 2 := lost_edges_card s t hg x hx hu
  have hL : (lostCells s t x).card ≤ 2*E.card := lost_cells_bound s t x
  by_cases h0 : E.card=0
  · obtain ⟨i,u,hi,he⟩ := zero_covers x hx
    refine ⟨.inl i,u,x i,hi,he,?_⟩
    rw [zero_param_card]
    omega
  · have hp : 0<E.card := by omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp hp
    have hxe := (mem_lostEdges s t x e).mp he
    by_cases h1 : E.card=1
    · have hn : edgeLine s t e ≠ 0 := by
        intro H
        exact line_two_ne_zero s t hg.1 e (congrFun H 2)
      obtain ⟨i,j,u,hi,hij,_,H⟩ := one_covers (edgeLine s t e) x hn hx hxe
      refine ⟨.inr (.inl (e,i,j)),u,x i,hi,H,?_⟩
      rw [one_param_card e i j hij]
      omega
    · have hp' : 0<(E.erase e).card := by
        rw [Finset.card_erase_of_mem he]
        omega
      obtain ⟨f,hf⟩ := Finset.card_pos.mp hp'
      obtain ⟨hfe,hfE⟩ := Finset.mem_erase.mp hf
      have hxf := (mem_lostEdges s t x f).mp hfE
      obtain ⟨k,hk,_,H⟩ := two_covers (edgeLine s t e) (edgeLine s t f) x
        (independent_edges s t hg.1 hg.2.1 e f (Ne.symm hfe)) hx hxe hxf
      refine ⟨.inr (.inr (e,f,k)),fun i => Fin.elim0 i,x k,hk,H,?_⟩
      rw [two_param_card]
      omega

/-- Scaling to a chart does not introduce or remove lost secants. -/
theorem secant_div (s t : Fin m → ℂ) (x : Vec) (c : ℂ) (i j : Fin m) :
    secantEval s t (fun l => x l/c) i j=secantEval s t x i j/c := by
  unfold secantEval
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem lost_exact (s t : Fin m → ℂ) (x : Vec) (c : ℂ) (hc : c ≠ 0)
    (i j : Fin m) (hij : i ≠ j) :
    (i,j) ∈ lostCells s t x ↔ secantEval s t (fun l => x l/c) i j=0 := by
  rw [mem_lostCells,secant_div,and_iff_right hij]
  constructor
  · intro h
    rw [h,zero_div]
  · intro h
    by_contra hn
    exact div_ne_zero hn hc h

#print axioms exists_good
#print axioms lost_edges_card
#print axioms covers
#print axioms lost_exact

end ResearchVerification.Friedland.TripleUnmarkedCharts
