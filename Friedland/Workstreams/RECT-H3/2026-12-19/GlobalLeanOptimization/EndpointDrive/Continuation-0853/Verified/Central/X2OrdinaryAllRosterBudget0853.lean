import X2MarkedOriginalRosterCounts0534
namespace RectangularH3.X2
open RectangularH3.X1
variable {G : Type*} [Fintype G] [DecidableEq G] {B : G→Type*}
  [∀u,Fintype (B u)] [∀u,DecidableEq (B u)]

/-- All ordinary owners, including starless j, charge exactly K rather
than every available j column. The excluded g,p,i counts are zero in
the same literal roster. -/
theorem x2_ordinary_all_roster_budget0853
    (g p i : G) (hgp : g≠p) (hig : i≠g) (hip : i≠p) (K : ℕ) :
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let active := fun u : G=>decide (u≠g ∧ u≠p ∧ u≠i)
    (∑u : G, if active u then K else ownerCounts0113 Sigma.fst roster u)
      =(Fintype.card G-3)*K := by
  classical
  intro roster active
  let O : Finset G := ((Finset.univ.erase g).erase p).erase i
  have hm (u : G) : u∈O ↔ u≠g∧u≠p∧u≠i := by
    simp only [O,Finset.mem_erase,Finset.mem_univ,and_true]
    tauto
  have hc : O.card=Fintype.card G-3 := by
    have hpM : p∈(Finset.univ : Finset G).erase g := by simp [hgp.symm]
    have hiM : i∈((Finset.univ : Finset G).erase g).erase p := by simp [hig,hip]
    simp only [O,Finset.card_erase_of_mem hiM,Finset.card_erase_of_mem hpM,
      Finset.card_erase_of_mem (Finset.mem_univ g),Finset.card_univ]
    omega
  have hf (u : G) : (if active u then K else ownerCounts0113 Sigma.fst roster u) =
      if u∈O then K else 0 := by
    have hh := x2_original_roster_owner_count0534 (B:=B) g p i u
    change ownerCounts0113 Sigma.fst roster u = _ at hh
    by_cases h : u≠g∧u≠p∧u≠i
    · have hO : u∈O := (hm u).mpr h
      simp [active,h,hO]
    · have hO : u∉O := fun z=>h ((hm u).mp z)
      simp [active,h,hO,hh]
  rw [Finset.sum_congr rfl (fun u _=>hf u),←Finset.sum_filter]
  simp [hc]
#print axioms x2_ordinary_all_roster_budget0853
end RectangularH3.X2
