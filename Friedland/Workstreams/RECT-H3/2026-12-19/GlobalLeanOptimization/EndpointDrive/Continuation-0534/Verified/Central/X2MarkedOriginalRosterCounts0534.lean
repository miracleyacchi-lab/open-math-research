import X2ActualCountFibres0245
namespace RectangularH3.X2
open RectangularH3.X1
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {B : G→Type*} [∀u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))]

/-- Actual original basic labels: the literal filter excludes the
two used-third owners and the primary. -/
theorem x2_original_roster_owner_count0534 (g p i u : G) :
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    ownerCounts0113 Sigma.fst roster u =
      if u≠g ∧ u≠p ∧ u≠i then Fintype.card (B u) else 0 := by
  intro roster
  rw [←card_actual_basic_fibre0245]
  by_cases h : u≠g∧u≠p∧u≠i
  · have hf : actualBasicFibre0245 roster u=Finset.univ := by
      ext l
      simp [actualBasicFibre0245,roster,h.1,h.2.1,h.2.2]
    simp [hf,h]
  · have hf : actualBasicFibre0245 roster u=∅ := by
      ext l
      simp [actualBasicFibre0245,roster,h]
    simp [hf,h]

/-- Active ordinary groups are exactly all owners except g,p,i,j.
Actual Hall charge is (a−4)K plus the exceptional j-basic roster. -/
theorem x2_original_roster_budget_count0534
    (g p i j : G) (hgp : g≠p) (hig : i≠g) (hip : i≠p)
    (hjg : j≠g) (hjp : j≠p) (hji : j≠i) (K : ℕ) :
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let sr := roster.filter (fun l=>l.1=j)
    let active := fun u : G=>decide (u≠g ∧ u≠p ∧ u≠i ∧ u≠j)
    sr.card=Fintype.card (B j) ∧
      (∑u : G, if active u then K else ownerCounts0113 Sigma.fst roster u)
        =(Fintype.card G-4)*K+Fintype.card (B j) := by
  classical
  intro roster sr active
  have hCount (u : G) : ownerCounts0113 Sigma.fst roster u =
      if u≠g∧u≠p∧u≠i then Fintype.card (B u) else 0 :=
    x2_original_roster_owner_count0534 (B:=B) g p i u
  have hSr : sr.card=Fintype.card (B j) := by
    change ownerCounts0113 Sigma.fst roster j=_
    rw [hCount,if_pos ⟨hjg,hjp,hji⟩]
  refine ⟨hSr,?_⟩
  let O : Finset G := (((Finset.univ.erase g).erase p).erase i).erase j
  have hm (u : G) : u∈O ↔ u≠g∧u≠p∧u≠i∧u≠j := by
    simp only [O,Finset.mem_erase,Finset.mem_univ,and_true]
    tauto
  have hc : O.card=Fintype.card G-4 := by
    have hpM : p∈(Finset.univ : Finset G).erase g := by simp [hgp.symm]
    have hiM : i∈((Finset.univ : Finset G).erase g).erase p := by simp [hig,hip]
    have hjM : j∈(((Finset.univ : Finset G).erase g).erase p).erase i := by simp [hjg,hjp,hji]
    simp only [O,Finset.card_erase_of_mem hjM,Finset.card_erase_of_mem hiM,
      Finset.card_erase_of_mem hpM,Finset.card_erase_of_mem (Finset.mem_univ g),Finset.card_univ]
    omega
  have hf (u : G) : (if active u then K else ownerCounts0113 Sigma.fst roster u) =
      (if u∈O then K else 0) + (if u=j then Fintype.card (B j) else 0) := by
    by_cases hu : u=j
    · subst u
      have hO : j∉O := by simp [hm]
      simp [active,hjg,hjp,hji,hO,hCount]
    · by_cases h : u≠g∧u≠p∧u≠i
      · have hO : u∈O := (hm u).mpr ⟨h.1,h.2.1,h.2.2,hu⟩
        simp [active,h.1,h.2.1,h.2.2,hu,hO]
      · have hO : u∉O := fun z=>h ⟨((hm u).mp z).1,((hm u).mp z).2.1,((hm u).mp z).2.2.1⟩
        simp [active,h,hCount,hO,hu]
  rw [Finset.sum_congr rfl (fun u _=>hf u),Finset.sum_add_distrib]
  have hOsum : (∑u : G,if u∈O then K else 0)=O.card*K := by
    rw [←Finset.sum_filter]
    simp
  have hjsum : (∑u : G,if u=j then Fintype.card (B j) else 0)=Fintype.card (B j) := by simp
  rw [hOsum,hjsum,hc]

/-- Exact two Hall inequalities from X1 and δ=Kℓ−h0. Basic-only
capacity (δ≤roster.card) remains a separate necessary hypothesis. -/
theorem x2_marked_x1_numeric_budget0534 (a K ell h0 pj dj rj δ : ℕ)
    (hδ : h0+δ=K*ell)
    (hX1a : (a-4)*K+pj≤δ)
    (hX1b : pj+(K-min K (pj-(dj-rj)))*ell≤δ) :
    h0+pj≤min K (pj-(dj-rj))*ell ∧ (a-4)*K+pj≤K*ell-h0 := by
  let b' := min K (pj-(dj-rj))
  have hB : b'≤K := min_le_left _ _
  have hSplit : b'+(K-b')=K := Nat.add_sub_of_le hB
  have hMul : b'*ell+(K-b')*ell=K*ell := by
    rw [←Nat.add_mul,hSplit]
  change pj+(K-b')*ell≤δ at hX1b
  exact ⟨by change h0+pj≤b'*ell; omega,by omega⟩

#print axioms x2_original_roster_owner_count0534
#print axioms x2_original_roster_budget_count0534
#print axioms x2_marked_x1_numeric_budget0534
end RectangularH3.X2
