import PureSlices
namespace ResearchVerification.Friedland.SquareH2.PureSlices
open Matrix LiteralParameterGlue
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {a q h p : ℕ}

abbrev Slot (h p : ℕ) := Unit ⊕ Fin h ⊕ Fin h ⊕ Fin p
abbrev Choices (a q h : ℕ) := Fin q → Fin a → LA h × LA h

def marks (c : Choices a q h) : YZ a q h → ℂ :=
  fun x => if (if x.2.2.1 then (c x.1 x.2.1).2 else (c x.1 x.2.1).1) = x.2.2.2 then 1 else 0

def point (b : Fin q) (w : LA h × LA h) : Axis q h × Axis q h :=
  (axisAt b w.1,axisAt b w.2)

def probe (c : Choices a q h) (i : Fin a) : Test a q h → Axis q h × Axis q h
  | (b,.inl t) => point b (c b t)
  | (b,.inr (.inl u)) => point b (u,(c b i).2)
  | (b,.inr (.inr w)) => point b ((c b i).1,w)

theorem read_Y (c : Choices a q h) (b : Fin q) (t : Fin a) (u : Axis q h) :
    Y (source (marks c)) (.inl (b,t)) u = if axisAt b (c b t).1=u then 1 else 0 := by
  rcases u with ⟨d,j⟩|j <;> cases h : (c b t).1 <;>
    simp [Y,marks,source,h,axisAt,ite_and]

theorem read_Z (c : Choices a q h) (b : Fin q) (t : Fin a) (u : Axis q h) :
    Z (source (marks c)) (.inl (b,t)) u = if axisAt b (c b t).2=u then 1 else 0 := by
  rcases u with ⟨d,j⟩|j <;> cases h : (c b t).2 <;>
    simp [Z,marks,source,h,axisAt,ite_and]

theorem read_slice (c : Choices a q h) (i : Fin a) (r : Test a q h) (x : Cell q h) :
    slice (marks c) i r x = if probe c i r=pair x then 1 else 0 := by
  unfold slice
  rw [Matrix.submatrix_apply,read_entry]
  have hx : ∀ b : Fin q, X (source (marks c)) (.inl (b,i)) i = 1 := by
    intro b
    simp [X,source]
  rcases r with ⟨b,t|t|t⟩ <;>
    simp [testEq,localEq,entry,read_Y,read_Z,hx,probe,point,Prod.ext_iff,ite_and]
  all_goals split_ifs <;> simp_all

theorem from_probe (c : Choices a q h) (i : Fin a)
    (hc : ∀ x : Cell q h,∃ r,probe c i r=pair x) :
    Function.Injective (slice (marks c) i).mulVec := by
  intro v w he
  funext x
  obtain ⟨r,hr⟩ := hc x
  have e := congrFun he r
  simpa [Matrix.mulVec,dotProduct,read_slice,hr,pair_inj.eq_iff,ite_mul] using e

def put (d : Fin q × Fin p → Fin h × Fin h) (b : Fin q) : Slot h p → LA h × LA h
  | .inl _ => (.inl 1,.inl 1)
  | .inr (.inl u) => (.inl 1,.inr u)
  | .inr (.inr (.inl u)) => (.inr u,.inl 1)
  | .inr (.inr (.inr t)) => (.inr (d (b,t)).1,.inr (d (b,t)).2)

theorem arrange (i : Fin a) (ha : 2*h+2+p≤a) (hq : h*h≤q*p) (hh : 0<h) :
    ∃ c : Choices a q h, ∀ x : Cell q h, ∃ r,probe c i r=pair x := by
  classical
  have lt : Fintype.card (Slot h p) ≤ Fintype.card {t : Fin a // t≠i} := by
    rw [Fintype.card_subtype_compl (fun t => t=i)]
    simp [Slot]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le lt
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h × Fin h) ≤ Fintype.card (Fin q × Fin p) by simpa using hq)
  let f : Slot h p → Fin a := fun u => (e u).1
  have hf : Function.Injective f := fun _ _ hu => e.injective (Subtype.ext hu)
  let z : Fin h := ⟨0,hh⟩
  let d := Function.extend g id (fun _ => (z,z))
  let c : Choices a q h := fun b => Function.extend f (put d b) (fun _ => (.inl 0,.inl 0))
  have own (b : Fin q) : c b i=(.inl 0,.inl 0) := by
    exact Function.extend_apply' _ _ _ (fun ⟨u,hu⟩ => (e u).2 hu)
  have other (b : Fin q) (w : Slot h p) : c b (f w)=put d b w :=
    hf.extend_apply _ _ _
  refine ⟨c,?_⟩
  rintro (⟨u,w⟩|⟨b,⟨j,k⟩|⟨j,k⟩⟩)
  · have eg : d (g (u,w))=(u,w) := g.injective.extend_apply _ _ _
    refine ⟨((g (u,w)).1,.inl (f (.inr (.inr (.inr (g (u,w)).2))))),?_⟩
    simp [probe,other,put,eg,point,pair,axisAt]
  · fin_cases j
    · exact ⟨(b,.inr (.inr k)),by simp [probe,own,point,pair,axisAt]⟩
    · rcases k with k|k
      · fin_cases k
        · exact ⟨(b,.inr (.inl (.inl 1))),by simp [probe,own,point,pair,axisAt]⟩
        · exact ⟨(b,.inl (f (.inl ()))),by simp [probe,other,put,point,pair,axisAt]⟩
      · exact ⟨(b,.inl (f (.inr (.inl k)))),by simp [probe,other,put,point,pair,axisAt]⟩
  · fin_cases k
    · exact ⟨(b,.inr (.inl (.inr j))),by simp [probe,own,point,pair,axisAt]⟩
    · exact ⟨(b,.inl (f (.inr (.inr (.inl j))))),by simp [probe,other,put,point,pair,axisAt]⟩

theorem pure_heads (a m q h p : ℕ) (ha : 2*h+2+p≤a) (hq : h*h≤q*p)
    (hh : 0<h) (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a) :
    SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨D,hD⟩ := common_slices (a:=a) (q:=q) (h:=h) (fun i => by
    obtain ⟨c,hc⟩ := arrange i ha hq hh
    exact ⟨marks c,from_probe c i hc⟩)
  exact bounded_of_local a m q h 0 (by omega) hm hr D hD

theorem pure11 : SquareWidthAnchors.BoundedSquare 11 36 :=
  pure_heads 11 36 16 4 1 (by decide) (by decide) (by decide) rfl (by decide)
theorem pure13 : SquareWidthAnchors.BoundedSquare 13 55 :=
  pure_heads 13 55 25 5 1 (by decide) (by decide) (by decide) rfl (by decide)
#print axioms pure_heads
#print axioms pure11
#print axioms pure13
end
end ResearchVerification.Friedland.SquareH2.PureSlices
