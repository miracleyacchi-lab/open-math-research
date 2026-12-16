import FoldCluster34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}

theorem except_one {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (card : Fintype.card I=m+1) (v : I) :
    ∃ p : Fin m ↪ I, ∀ i, i≠v → ∃ k, p k=i := by
  have hc : Fintype.card {i : I // i≠v}=m := by
    rw [Fintype.card_subtype_compl (fun i => i=v),Fintype.card_subtype_eq,card];omega
  let E := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨fun i => (E i).val,fun _ _ e => E.injective (Subtype.ext e)⟩,?_⟩
  intro i h
  exact ⟨E.symm ⟨i,h⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩

theorem star3 (j : Double.Col n g h f) (a : Fin 2 ↪ A n) (p : B n) :
    Pack 2 (fun S : T n g h f => Active S →
      (∀ i w, cell (xA (a i)) j w ∈ S) ∧ (∀ w, cell (xB p) j w ∈ S)) := by
  refine Pack.ofType (Fintype.card_fin 2)
    (fun k => two (xB p) (xA (a k))) (fun _ => e j) ?_
  intro S P H
  have sum (k w) : cell (xB p) j w + cell (xA (a k)) j w ∈ S := by
    convert P k w using 1
    funext v
    simp only [cell,ten,two,Pi.add_apply]
    ring
  have turn (k) := (S.add_mem_iff_left (H.a (a k) j)).mp (sum k _)
  have P := four_cell S (xB p) j
    (code_inj.ne (neB (by simp : (p,false)≠(p,true))))
    (code_inj.ne (neAB (a 0) p false).symm) (code_inj.ne (neAB (a 1) p false).symm)
    (code_inj.ne (neAB (a 0) p true).symm) (code_inj.ne (neAB (a 1) p true).symm)
    (code_inj.ne (neA (a.injective.ne (by decide : (0:Fin 2)≠1))))
    (H.b p false j) (H.b p true j) (turn 0) (turn 1)
  exact ⟨fun i w => (S.add_mem_iff_right (P w)).mp (sum i w),P⟩

theorem reserve5 : ReserveAll 0 g h f 2 := by
  intro j i k
  obtain ⟨a,ha⟩ := except_one (m:=2) (show Fintype.card (A 0)=2+1 by rw [Fintype.card_fin]) i
  obtain ⟨b,hb⟩ := except_one (m:=1) (show Fintype.card (B 0)=1+1 by rw [Fintype.card_fin]) k
  apply (star3 j a (b 0)).map
  intro S p H
  constructor
  · intro l e
    obtain ⟨u,rfl⟩ := ha l e
    exact (p H).1 u
  intro l e
  obtain ⟨u,rfl⟩ := hb l e
  rw [Subsingleton.elim u 0]
  exact (p H).2

theorem four_singles (j : Double.Col n g h f) (a : Fin 4 ↪ A n) :
    Pack 3 (fun S : T n g h f => Active S → ∀ i w, cell (xA (a i)) j w ∈ S) := by
  let t : Fin 4 ↪ Fin (count n g h) :=
    ⟨fun i => code (α (a i)),fun i j e => by
      by_contra h;exact code_inj.ne (neA (a.injective.ne h)) e⟩
  refine Pack.ofType (Fintype.card_fin 3)
    (fun k => two (xA (a k.castSucc)) (xA (a k.succ))) (fun _ => e j) ?_
  intro S P H
  have sum (k : Fin 3) (w) :
      cell (xA (a k.castSucc)) j w + cell (xA (a k.succ)) j w ∈ S := by
    convert P k w using 1
    funext v
    simp only [cell,ten,two,Pi.add_apply]
    ring
  exact four_chain S (fun k => xA (a k)) (fun _ => j) t
    (fun k => H.a (a k) j) (sum 0) (sum 1) (sum 2)

theorem two_doubles (j : Double.Col n g h f) (b : Fin 2 ↪ B n) :
    Pack 1 (fun S : T n g h f => Active S → ∀ i w, cell (xB (b i)) j w ∈ S) := by
  have ne (i : Fin 2) : code (β (g:=g) (h:=h) (b i) false)≠code (β (b i) true) :=
    code_inj.ne (neB (by simp))
  have N (u v) : code (β (g:=g) (h:=h) (b 0) u)≠code (β (b 1) v) :=
    code_inj.ne (neB (fun e => b.injective.ne (by decide : (0:Fin 2)≠1) (congrArg Prod.fst e)))
  refine Pack.one (two (xB (b 0)) (xB (b 1))) (e j) ?_
  intro S p H
  have U := separate S (xB (b 0)) (xB (b 1)) j j
    (ne 0) (N false false) (N false true) (N true false) (N true true) (ne 1)
    (H.b _ false _) (H.b _ true _) (H.b _ false _) (H.b _ true _) (by
      intro w
      convert p w using 1
      funext v
      simp only [cell,ten,two,Pi.add_apply]
      ring)
  intro i
  fin_cases i
  · exact U.1
  exact U.2

theorem reserve8 : ReserveAll 1 g h f 4 := by
  intro j i k
  obtain ⟨a,ha⟩ := except_one (m:=4) (show Fintype.card (A 1)=4+1 by rw [Fintype.card_fin]) i
  obtain ⟨b,hb⟩ := except_one (m:=2) (show Fintype.card (B 1)=2+1 by rw [Fintype.card_fin]) k
  apply ((four_singles j a).zip (two_doubles j b)).map
  rintro S ⟨p,q⟩ H
  constructor
  · intro l e
    obtain ⟨u,rfl⟩ := ha l e
    exact p H u
  intro l e
  obtain ⟨u,rfl⟩ := hb l e
  exact q H u

#print axioms reserve5
#print axioms reserve8
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
