import AxisSplitWidth

/-!
A separation bound for *cuts* of a system of subspaces. All constraints
on the left can be swapped simultaneously with those of another copy.
Costs depend only on the shared coordinates and unused slack.
-/
namespace RectangularH3.AxisGraph.Many
open Module Submodule Split

def toll (n : ℕ) := n.choose (n/2)

variable {I T V : Type} [Fintype I] [Fintype T] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ V]

omit [Module.Finite ℂ V] in
theorem seam_wedge {P K X Y : Submodule ℂ V} (hx : X≤P) (hy : Y≤K)
    (hd : Disjoint P K) {x y : V} (hp : x∈P) (hk : y∈K) (he : x-y∈X⊔Y) :
    x∈X := by
  obtain ⟨u,hu,v,hv,hs⟩ := Submodule.mem_sup.mp he
  have h : x-u=y+v := by
    calc
      _ = y+(x-y)-u := by abel
      _ = y+v := by rw [← hs];abel
  have h' : x-u=0 := Submodule.disjoint_def.mp hd _ (P.sub_mem hp (hx hu))
    (h.symm ▸ K.add_mem hk (hy hv))
  exact (sub_eq_zero.mp h').symm ▸ hu

private theorem bridge_rank {P K X Y : Submodule ℂ V} (hx : X≤P) (hy : Y≤K)
    (hd : Disjoint P K) :
    finrank ℂ (P.map (X⊔Y).mkQ)+finrank ℂ X=finrank ℂ P := by
  let W := X⊔Y
  have hk : LinearMap.ker (W.mkQ.domRestrict P)=X.comap P.subtype := by
    ext x
    rw [LinearMap.mem_ker]
    change W.mkQ x.val=0 ↔ x.val∈X
    rw [← LinearMap.mem_ker,W.ker_mkQ]
    exact ⟨fun h => seam_wedge hx hy hd x.property (K.zero_mem)
      (by rw [sub_zero];exact h),fun h => (show X≤W from le_sup_left) h⟩
  have he := (W.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,hk,(Submodule.comapSubtypeEquivOfLe hx).finrank_eq] at he
  exact he

theorem bridge {l r w : ℕ} (P K : I → Submodule ℂ V)
    (X Y : Submodule ℂ V) (hX : ∀ i, X≤P i) (hY : ∀ i, Y≤K i)
    (hP : ∀ i, finrank ℂ V≤finrank ℂ (P i)+r)
    (hK : ∀ i, finrank ℂ V≤finrank ℂ (K i)+l)
    (hd : ∀ i, Disjoint (P i) (K i))
    (hw : l+r≤finrank ℂ X+finrank ℂ Y+w)
    (hsize : toll w<Fintype.card I) :
    ∃ i j, i≠j ∧ Disjoint (P i) (K j) := by
  classical
  by_contra hn
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hsize)
  let W := X⊔Y
  let z := l+r-finrank ℂ V
  let s := l-finrank ℂ X
  have hp (j : I) : finrank ℂ (P j)≤l := by
    have h := finrank_sup_add_finrank_inf_eq (P j) (K j)
    rw [(hd j).eq_bot,finrank_bot] at h
    have := (P j ⊔ K j).finrank_le
    have := hK j
    omega
  have hle : Fintype.card I ≤ (finrank ℂ (V ⧸ W)+z).choose s := by
    apply padded (fun j => (P j).map W.mkQ) (fun j => (K j).map W.mkQ)
    · intro j
      have he := bridge_rank (hX j) (hY j) (hd j)
      have := hp j
      unfold W s
      omega
    · intro j
      have he := bridge_rank (hX j) (hY j) (hd j)
      have := hP j
      unfold W s z
      omega
    · intro j
      apply Submodule.disjoint_def.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      have hz : x-y∈W := by rw [← W.ker_mkQ,LinearMap.mem_ker,map_sub,he,sub_self]
      rw [← LinearMap.mem_ker,W.ker_mkQ]
      exact (show X≤W from le_sup_left) (seam_wedge (hX j) (hY j) (hd j) hx hy hz)
    · intro j k hjk hD
      apply hn
      refine ⟨j,k,hjk,Submodule.disjoint_def.mpr ?_⟩
      intro x hx hk
      have hz : W.mkQ x=0 := Submodule.disjoint_def.mp hD _ ⟨x,hx,rfl⟩ ⟨x,hk,rfl⟩
      rw [← LinearMap.mem_ker,W.ker_mkQ] at hz
      have h : x∈X := seam_wedge (hX j) (hY j) (hd j) hx (K j).zero_mem
        (by rw [sub_zero];exact hz)
      exact Submodule.disjoint_def.mp (hd k) x (hX k h) hk
  have hxy : Disjoint X Y := (hd i).mono (hX i) (hY i)
  have hW : finrank ℂ W=finrank ℂ X+finrank ℂ Y := by
    have hh := finrank_sup_add_finrank_inf_eq X Y
    rwa [hxy.eq_bot,finrank_bot,add_zero] at hh
  have ht : finrank ℂ (V ⧸ W)+z≤w := by
    have := W.finrank_quotient_add_finrank
    have := hp i
    have := hP i
    unfold z
    omega
  exact (not_le_of_gt hsize) (hle.trans ((Nat.choose_le_choose s ht).trans
    (Nat.choose_le_middle s w)))

theorem cut_bridge {s w : ℕ} (K : I → T → Submodule ℂ V) (S : Finset T) [DecidableEq T]
    (hcod : ∀ i t, finrank ℂ V≤finrank ℂ (K i t)+s)
    (hok : ∀ i, ∀ x : V, (∀ t, x∈K i t) → x=0) (X Y : Submodule ℂ V)
    (hX : ∀ i t, t∉S → X≤K i t) (hY : ∀ i t, t∈S → Y≤K i t)
    (hw : Fintype.card T*s≤finrank ℂ X+finrank ℂ Y+w)
    (hsize : toll w<Fintype.card I) :
    ∃ i j, i≠j ∧ ∀ x : V, (∀ t, t∉S → x∈K i t) → (∀ t, t∈S → x∈K j t) → x=0 := by
  let P (i) := cut (K i) Sᶜ
  let Q (i) := cut (K i) S
  have hx (i) : X≤P i := fun _ h t ht => hX i t (Finset.mem_compl.mp ht) h
  have hy (i) : Y≤Q i := fun _ h t ht => hY i t ht h
  have hd (i) : Disjoint (P i) (Q i) := by
    apply Submodule.disjoint_def.mpr
    intro x h k
    exact hok i x (fun t => if e : t∈S then k t e else h t (Finset.mem_compl.mpr e))
  have hm := Finset.card_add_card_compl S
  have hw' : S.card*s+Sᶜ.card*s≤finrank ℂ X+finrank ℂ Y+w := by
    rw [← Nat.add_mul,hm]
    exact hw
  obtain ⟨i,j,he,g⟩ := bridge P Q X Y hx hy (fun t => cut_rank _ (hcod t) Sᶜ)
    (fun t => cut_rank _ (hcod t) S) hd hw' hsize
  exact ⟨i,j,he,fun x h k => Submodule.disjoint_def.mp g x
    (fun t ht => h t (Finset.mem_compl.mp ht)) k⟩

#print axioms bridge
#print axioms cut_bridge
end RectangularH3.AxisGraph.Many

/-!
Incidence with explicit cut support. The first lemma tightens Early39Incidence.deal
by retaining the position formula needed for adjacency. For a cut after an
arbitrary row, all complete pivot intervals strictly to either side are
invisible to the opposite side. At most one interval can cross the cut.
-/
namespace RectangularH3.AxisGraph.Many
theorem straight {d s h u : ℕ} (hs : 0<s) (hd : s≤d) (hu : d*u≤h*s) :
    ∃ e : Fin h → Fin s ↪ Fin d, ∃ a : Fin d → Fin u ↪ Fin h,
      (∀ g t, ∃ j, e (a g t) j=g) ∧
      (∀ g t, (a g t).val=(g.val+d*t.val)/s) := by
  have hd' := hs.trans_le hd
  let e (i : Fin h) : Fin s ↪ Fin d := ⟨fun j => hue hd' (i.val*s+j.val),by
    intro j k he
    have hmod : (i.val*s+j.val)%d = (i.val*s+k.val)%d := congrArg Fin.val he
    have hw := Nat.mod_add_div (i.val*s+j.val) d
    have hz := Nat.mod_add_div (i.val*s+k.val) d
    have heq : (i.val*s+j.val)/d = (i.val*s+k.val)/d := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at this
        omega
    rw [hmod,heq] at hw
    exact Fin.ext (by omega)⟩
  let n (g : Fin d) (t : Fin u) := g.val+d*t.val
  have inRange (g : Fin d) (t : Fin u) : n g t/s<h := by
    rw [Nat.div_lt_iff_lt_mul hs]
    have hw := Nat.mul_le_mul_left d (Nat.succ_le_of_lt t.isLt)
    rw [Nat.mul_succ] at hw
    unfold n
    omega
  let a (g : Fin d) : Fin u ↪ Fin h := ⟨fun t => ⟨n g t/s,inRange g t⟩,by
    intro j k he
    have hdiv : n g j/s=n g k/s := congrArg Fin.val he
    have hw := Nat.mod_add_div (n g j) s
    have hz := Nat.mod_add_div (n g k) s
    have hj := Nat.mod_lt (n g j) hs
    have hk := Nat.mod_lt (n g k) hs
    rw [hdiv] at hw
    unfold n at hw hz hj hk
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at this
      omega⟩
  refine ⟨e,a,?_,fun _ _ => rfl⟩
  intro g t
  refine ⟨⟨n g t%s,Nat.mod_lt _ hs⟩,Fin.ext ?_⟩
  change (n g t/s*s+n g t%s)%d=g.val
  rw [Nat.mul_comm (n g t/s),Nat.add_comm,Nat.mod_add_div,show n g t=g.val+d*t.val from rfl,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]


variable {H P : Type} [Fintype P]

def Seamed (M : H → P → ℂ) : Prop :=
  ∀ i j, i≠j → ∃ S : Finset H, i∈S ∧ j∉S ∧ ∃ X Y : Finset P,
    Fintype.card P-1≤X.card+Y.card ∧
    (∀ r, r∉S → ∀ t∈X, M r t=0) ∧
    (∀ r, r∈S → ∀ t∈Y, M r t=0)

theorem cuttable {d s h u : ℕ} (hs : 0<s) (hd : 0<d)
    (a : Fin d → Fin u ↪ Fin h) (ha : ∀ g t, (a g t).val=(g.val+d*t.val)/s)
    (M : Fin h → Fin u → ℂ) (hm : ∀ i j, (∀ g, a g j≠i) → M i j=0) :
    Seamed M := by
  have localize (g : Fin d) (t : Fin u) :
      d*t.val < ((a g t).val+1)*s ∧ (a g t).val*s<d*(t.val+1) := by
    rw [ha,Nat.mul_succ]
    have hu : g.val+d*t.val < ((g.val+d*t.val)/s+1)*s :=
      (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
    have ht := Nat.div_mul_le_self (g.val+d*t.val) s
    omega
  have make (i j : Fin h) (hij : i<j) :
      ∃ S : Finset (Fin h), i∈S ∧ j∉S ∧ ∃ X Y : Finset (Fin u),
      Fintype.card (Fin u)-1≤X.card+Y.card ∧
      (∀ r, r∉S → ∀ t∈X, M r t=0) ∧
      (∀ r, r∈S → ∀ t∈Y, M r t=0) := by
    let n := (i.val+1)*s
    let k := n/d
    let S := Finset.univ.filter fun r : Fin h => r.val ≤ i.val
    let X := Finset.univ.filter fun t : Fin u => t.val<k
    let Y := Finset.univ.filter fun t : Fin u => k<t.val
    have hi : i.val<j.val := hij
    refine ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩,fun hj => (not_le_of_gt hi) (Finset.mem_filter.mp hj).2,X,Y,?_,?_,?_⟩
    · rw [Fintype.card_fin]
      have hc := Finset.card_add_card_compl X
      rw [Fintype.card_fin] at hc
      by_cases hk : k<u
      · let t : Fin u := ⟨k,hk⟩
        have hsub : Xᶜ ⊆ insert t Y := by
          intro v hv
          have hv' : ¬v.val<k := by simpa [X] using hv
          by_cases he : v.val=k
          · rw [show v=t from Fin.ext he];exact Finset.mem_insert_self t Y
          exact Finset.mem_insert_of_mem (by simp [Y];omega)
        have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le t Y)
        omega
      have he : X=Finset.univ := Finset.eq_univ_of_forall (fun t => by simp [X];omega)
      rw [he,Finset.card_univ,Fintype.card_fin]
      omega
    · intro r hr t ht
      have h1 : i.val+1≤r.val := lt_of_not_ge (fun e => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
      have h2 : t.val+1≤k := (Finset.mem_filter.mp ht).2
      have h3 := Nat.mul_le_mul_right s h1
      have h4 := (Nat.mul_le_mul_left d h2).trans (Nat.mul_div_le n d)
      apply hm
      intro g he
      have hh := (localize g t).2
      rw [he] at hh
      unfold n at h4
      omega
    · intro r hr t ht
      have h1 : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
      have h2 : n/d<t.val := (Finset.mem_filter.mp ht).2
      have h3 : (r.val+1)*s≤(i.val+1)*s := Nat.mul_le_mul_right s (Nat.succ_le_succ h1)
      have h4 := (Nat.div_lt_iff_lt_mul hd).mp h2
      rw [Nat.mul_comm t.val] at h4
      apply hm
      intro g he
      have hh := (localize g t).1
      rw [he] at hh
      unfold n at h4
      exact (not_lt_of_ge (h3.trans h4.le)) hh
  intro i j he
  rcases lt_or_gt_of_ne he with h|h
  · exact make i j h
  obtain ⟨S,hj,hi,X,Y,hc,hX,hY⟩ := make j i h
  exact ⟨Sᶜ,Finset.mem_compl.mpr hi,fun hj' => Finset.mem_compl.mp hj' hj,
    Y,X,by rw [add_comm];exact hc,fun r hr => hY r (by simpa using hr),
    fun r hr => hX r (Finset.mem_compl.mp hr)⟩

#print axioms straight
#print axioms cuttable
end RectangularH3.AxisGraph.Many
