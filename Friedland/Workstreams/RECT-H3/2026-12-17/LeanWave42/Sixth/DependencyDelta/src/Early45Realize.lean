import Early39Limit
import Early45Core

/-! A finite certificate language for auxiliary stars. A table
describes only incidences and labels, not any nonvanishing test.
The actual tangent theorem will use the Cauchy and seam lemmas. -/
namespace RectangularH3.AxisGraph.Many.Spatial
open Nodal Gale Pivot Split
noncomputable section
variable {u d h q s n b x z : ℕ}

structure Layout (d h u q n z : ℕ) where
  seat : Fin n → Fin (d+1) × Fin q
  rep : Fin (d+1) → Fin n
  pivot : Fin u → Fin n
  mark : Fin h → Fin (q+1) → Fin n
  route : Fin (d+1) → Fin u → Fin d
  tap : Fin z → Fin n → Option (Fin (d+1))

def Layout.Sound (T : Layout d h u q n z) (s : ℕ) : Prop :=
  (∀ i j, T.seat i=T.seat j → i=j) ∧
  (∀ g, (T.seat (T.rep g)).1=g) ∧
  (∀ t t', T.pivot t=T.pivot t' → t=t') ∧
  (∀ i j k, T.mark i j=T.mark i k → j=k) ∧
  (∀ i j t, T.mark i j≠T.pivot t) ∧
  (∀ k g, T.tap k (T.rep g)=none) ∧
  (∀ k t, T.tap k (T.pivot t)=none) ∧
  (∀ g t t', ((T.route g t).val+d*t.val)/s=((T.route g t').val+d*t'.val)/s → t=t') ∧
  ∀ g t, (T.seat (T.pivot t)).1≠g → ∀ i : Fin h,
    i.val=((T.route g t).val+d*t.val)/s →
    ∃ j, (T.seat (T.mark i j)).1=g ∨
      ∃ k, T.tap k (T.mark i j)=some g ∧ ∀ j', j'≠j → T.tap k (T.mark i j')=none

theorem route_rows (T : Layout d h u q n z) (hs : 0< s) (hd : s< d)
    (hdeal : d*u≤ h*s)
    (hi : ∀ g t t', ((T.route g t).val+d*t.val)/s=((T.route g t').val+d*t'.val)/s → t=t') :
    ∃ a : Fin (d+1) → Fin u ↪ Fin h,
      (∀ g t, (a g t).val=((T.route g t).val+d*t.val)/s) ∧
    ∀ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) → Seamed M ∧ Finished d s M := by
  have hd' := hs.trans hd
  obtain ⟨_,m,_,hm⟩ := straight hs hd.le hdeal
  let a (g : Fin (d+1)) : Fin u ↪ Fin h :=
    ⟨fun t => m (T.route g t) t,by
      intro j k he
      apply hi g
      rw [←hm,←hm]
      exact congrArg Fin.val he⟩
  refine ⟨a,fun _ _ => hm _ _,?_⟩
  intro M hM
  have hh : ∀ i j, (∀ g, m g j≠i) → M i j=0 :=
    fun i j h => hM i j (fun g => h (T.route g j))
  refine ⟨cuttable hs hd' m hm M hh,?_⟩
  intro i t hi'
  apply hh
  intro g he
  have ht : (m g t).val< i.val := by
    rw [hm,Nat.div_lt_iff_lt_mul hs]
    rw [Nat.mul_succ] at hi'
    omega
  rw [he] at ht
  omega

#print axioms route_rows

theorem palette45 {N : Type} [Fintype N] {w : N → Fin (d+1) × Fin q} (hw : ∀ i j, w i=w j → i=j)
    (hn : Fintype.card N≤ b) (hL : (d+1)*q ≤ b+x) :
    ∃ l : N ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin (d+1),
      (∀ i, p (.inl (l i))=(w i).1) ∧ ∀ t : Fin (q+1) ↪ Fin b, Capacity (realMarks t (Fin x)) p := by
  classical
  let D := Fin (d+1) × Fin q
  let Q := Fin b ⊕ Fin x
  obtain ⟨l⟩ : Nonempty (N ↪ Fin b) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q] using hL)
  let l' := realMarks l (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l'
    (e.injective.comp (fun {i j} he => hw i j he)) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Prod.fst (fun _ => 0)
  have hh (t : D) : p (z t) = t.1 := hz.extend_apply _ _ _
  have hm (i : N) : p (l' i) = (w i).1 := by
    rw [← hσ]
    exact hh _
  refine ⟨l,p,hm,?_⟩
  intro t j
  let T := realMarks t (Fin x)
  let eK : Fin q ↪ Slots p j :=
    ⟨fun k => ⟨z (j,k),hh _⟩,fun _ _ h => congrArg Prod.snd (hz (congrArg Subtype.val h))⟩
  have h1 := Fintype.card_le_of_embedding eK
  rw [Fintype.card_fin] at h1
  have h3 := Fintype.card_subtype_compl (fun i : Fin (q+1) => p (T i)=j)
  rw [Fintype.card_fin] at h3
  change Fintype.card (Outside T p j) ≤ _
  exact h3.trans_le (by omega)

#print axioms palette45
end
end RectangularH3.AxisGraph.Many.Spatial

/-! Realize a star layout and lift each exact budget to the
integer lattice. Repeated private labels are permitted only
before the paid exterior exchange, never in the final grid. -/
namespace RectangularH3.AxisGraph.Many.Spatial
open Nodal Gale Pivot Split
noncomputable section
variable {a b c R d q s h u n z j v : ℕ}

set_option maxHeartbeats 900000 in
theorem physical {N : Type} [Fintype N] (seat : N → Fin (d+1) × Fin q)
    (rep : Fin (d+1) → N) (pivot : Fin u → N) (mark : Fin h → Fin (q+1) → N)
    (tap : Fin z → N → Option (Fin (d+1))) (m : Fin (d+1) → Fin u ↪ Fin h)
    (hw : ∀ i j, seat i=seat j → i=j)
    (hr : ∀ g, (seat (rep g)).1=g) (hy : ∀ t t', pivot t=pivot t' → t=t')
    (hi : ∀ i j k, mark i j=mark i k → j=k) (ht : ∀ i j t, mark i j≠pivot t)
    (hr' : ∀ k g, tap k (rep g)=none) (hy' : ∀ k t, tap k (pivot t)=none)
    (ho : ∀ g t, (seat (pivot t)).1≠g →
      ∃ j, (seat (mark (m g t) j)).1=g ∨
        ∃ k, tap k (mark (m g t) j)=some g ∧ ∀ j', j'≠j → tap k (mark (m g t) j')=none)
    (ha : 4≤ a) (_hb : a≤ b) (hn : Fintype.card N≤ b) (hz : z≤ a-3)
    (hcap : (d+1)*q ≤ b+(a-3-z)) (hR : a*b=R+(L a b+d)) :
    ∃ M : Fin h → Fin u → ℂ, (∀ i t, (∀ g, m g t≠i) → M i t=0) ∧
      ∃ π : Fin u → Fin R, Function.Injective π ∧
      ∃ g : Fin h → Fin (q+1) → Fin R, Good a b π M g ∧
        ∀ i j i' j', g i j=g i' j' → mark i j=mark i' j' := by
  classical
  let x := a-3-z
  have hx : x+z=a-3 := Nat.sub_add_cancel hz
  obtain ⟨l,p,hp,hcapa⟩ := palette45 (w:=seat) hw hn hcap
  let r (g : Fin (d+1)) := l (rep g)
  let y (t : Fin u) := l (pivot t)
  let θ := r 0
  let τ (k : Fin z) : Fin b → Option (Fin (d+1)) := Function.extend l (tap k) (fun _ => none)
  have hτ (k : Fin z) (w : N) : τ k (l w)=tap k w := l.injective.extend_apply _ _ _
  have hθ (k : Fin z) : τ k θ=none := (hτ k _).trans (hr' k _)
  have hrn (k : Fin z) (g) : τ k (r g)=none := (hτ k _).trans (hr' k _)
  have hyn (k : Fin z) (t) : τ k (y t)=none := (hτ k _).trans (hy' k _)
  have hpr (g : Fin (d+1)) : p (.inl (r g))=g := (hp _).trans (hr g)
  let e (i : Fin h) : Fin (q+1) ↪ Fin b :=
    ⟨fun j => l (mark i j),fun j k e => hi i j k (l.injective e)⟩
  have he (i : Fin h) (k : Fin (q+1)) (t : Fin u) : e i k≠y t :=
    fun e' => ht i k t (l.injective e')
  have hh (g : Fin (d+1)) (t : Fin u) (hne : p (.inl (y t))≠g) :
      ∃ k, Free p τ (e (m g t)) k g := by
    obtain ⟨k,hk⟩ := ho g t (fun h => hne ((hp _).trans h))
    refine ⟨k,?_⟩
    rcases hk with hh|⟨w,hw,hk⟩
    · exact .inl ((hp _).trans hh)
    · exact .inr ⟨w,(hτ w _).trans hw,fun j h => (hτ w _).trans (hk j h)⟩
  obtain ⟨M,hsparse,_,_,hxz⟩ := witness e y he p m r θ τ hθ hrn hyn hh hcapa
  let f : Fin R ≃ Labels p r θ (Fin z) := Fintype.equivOfCardEq (by
    rw [labels_card (r:=r) hpr]
    simp only [Fintype.card_fin]
    rw [show a-3-z+z=a-3 from hx]
    have hrep : d+1 ≤ b := by
      have hi' : Function.Injective r := by
        intro i j hij
        exact (hpr i).symm.trans ((congrArg (fun v => p (.inl v)) hij).trans (hpr j))
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi'
    have hit : (a-3)*(b-1)+a+3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1)+((a-3)+3)+3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a=a-3+3 by omega))
            (congrArg (3 * ·) (show b=b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3≤ a by omega),Nat.sub_add_cancel (show 1≤ b by omega)]
    unfold L at hR
    omega)
  let A : Fin a ≃ Rows (Fin x) (Fin z) := Fintype.equivOfCardEq (by
    simp only [Rows,Row,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega)
  have hyi : Function.Injective y := by
    intro t t' eq
    exact hy t t' (l.injective eq)
  let π (t : Fin u) := f.symm (.inl (.inl (y t)))
  let g := fun i t => f.symm (.inl (.inl (e i t)))
  have heq : f.symm ∘ tag (fun i k => .inl (.inl (e i k))) (fun t => .inl (.inl (y t))) =
      tag g π := by funext w; rcases w with ⟨_,_⟩|_ <;> rfl
  have H := gale_relabel A (Equiv.refl _) f hxz
  rw [heq] at H
  have hiπ : Function.Injective π :=
    fun _ _ hv => hyi (Sum.inl.inj (Sum.inl.inj (f.symm.injective hv)))
  have hG : Good a b π M g := by
    refine ⟨⟨_,_,H⟩,?_,?_⟩
    · exact fun i _ _ e' => (e i).injective (Sum.inl.inj (Sum.inl.inj (f.symm.injective e')))
    · exact fun i k t e' => he i k t (Sum.inl.inj (Sum.inl.inj (f.symm.injective e')))
  exact ⟨M,hsparse,π,hiπ,g,hG,fun _ _ _ _ he' =>
    l.injective (Sum.inl.inj (Sum.inl.inj (f.symm.injective he')))⟩

set_option maxHeartbeats 900000 in
theorem Layout.prefix (T : Layout d h u q n z) (hs : 0< s) (hd : s< d)
    (ok : T.Sound s) (ha : 4≤ a) (hb : a≤ b) (hn : n≤ b) (hz : z≤ a-3)
    (hcap : (d+1)*q ≤ b+(a-3-z)) (hdeal : d*u≤ h*s)
    (hL : L a b=d*q+s) (hR : a*b=R+(L a b+d))
    (hsize : h*(q+1)+u+toll (h*s-(u-1)*d) ≤ R+1)
    (hj : j≤ h) (hv : v≤ u) (hc : d*v≤ j*s) :
    Block a b R (j*(q+1)+v) j := by
  obtain ⟨hw,hr,hy,hi,ht,hr',hy',hinj,ho⟩ := ok
  obtain ⟨m,hm,hsp⟩ := route_rows T hs hd hdeal hinj
  obtain ⟨M,hsparse,π,hiπ,g,hG,_⟩ := physical T.seat T.rep T.pivot T.mark T.tap m
    hw hr hy hi ht hr' hy' (fun g t he => ho g t he _ (hm g t))
    ha hb (by simpa using hn) hz hcap hR
  obtain ⟨hoff,hfin⟩ := hsp M hsparse
  have hsize' : L a b+d=Fintype.card (Fin (q+1))*d+s := by rw [Fintype.card_fin,hL];ring
  have hzero (i : Fin h) (t : Fin u) (hi : j≤ i.val) (ht : t.val< v) : M i t=0 :=
    hfin i t ((Nat.mul_le_mul_left d ht).trans (hc.trans (Nat.mul_le_mul_right _ hi)))
  simpa only [Fintype.card_fin] using restrict_side ha hb hR hsize' hiπ hG hoff
    (by simpa only [Fintype.card_fin] using hsize) hj hv hzero

theorem Layout.grid (T : Layout d h u q n z) (hs : 0< s) (hd : s< d)
    (ok : T.Sound s) (H : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd' : 3≤ d) (hq : 2≤ q) (hh : 0< h) (hn : n≤ b) (hz : z≤ a-3)
    (hcap : (d+1)*q ≤ b+(a-3-z)) (he : h*s/d=u) (hL : L a b=d*q+s)
    (hsize : h*(q+1)+u+toll (h*s-(u-1)*d) ≤ expected a b c+1)
    (hfit : let D := expected a b c-c
            expected a b c≤ D/h*(h*(q+1)+u)+D%h*(q+1)+(D%h*s)/d) :
    GridSpan a b c (expected a b c) := by
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hdeal : d*u≤ h*s := by rw [←he];exact Nat.mul_div_le _ _
  have := toll_pos (h*s-(u-1)*d)
  have hp := fun {j v : ℕ} => T.prefix hs hd ok H.first H.ordered₁ hn hz hcap hdeal
    hL hR hsize (j:=j) (v:=v)
  refine strict_blocks H hE hd' hq hL hh he (by omega) (hp le_rfl le_rfl hdeal) ?_ hfit
  let j := (expected a b c-c)%h
  dsimp
  intro _
  have hj : j≤ h := (Nat.mod_lt _ hh).le
  have hv : j*s/d≤ u := (Nat.div_le_div_right (Nat.mul_le_mul_right s hj)).trans he.le
  exact hp hj hv (Nat.mul_div_le _ _)

#print axioms physical
#print axioms Layout.prefix
#print axioms Layout.grid
end
end RectangularH3.AxisGraph.Many.Spatial
