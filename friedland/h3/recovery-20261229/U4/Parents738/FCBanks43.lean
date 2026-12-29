import Terms738
set_option Elab.async false

/- From V24Main.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
variable (F : Frame738 a b c)
theorem centerIff (i j : Fin (expected a b c)) : F.center i = F.center j ↔ F.grp i = F.grp j :=
  ⟨F.center_inj i j,fun h=>by unfold center; rw [h]⟩

theorem tailBounds (G : Groups F.ps) : (part G).tail < 16 ∧ (part G).tail ≤ (part G).main := by
  have p := (F.price G.1).2
  cases part G <;> simp only [Piece.tail,Piece.main] <;> omega

theorem adjacentInj (i : Fin a) :
    Function.Injective (Sum.elim (F.ownerMark (nxt i)) (F.ownerMark i)) := by
  have w := F.pair_ne (nxt i)
  rw [show prior (nxt i) = i from (finRotate a).symm_apply_apply i] at w
  rintro (u|u) (v|v) h
  · exact congrArg Sum.inl ((F.ownerMark _).injective h)
  · exact (F.mark_ne w u v h).elim
  · exact (F.mark_ne w.symm u v h).elim
  exact congrArg Sum.inr ((F.ownerMark _).injective h)

include F in
theorem adjacentMass (i : Fin a) (h : mass a b c (nxt i) ≤ b) :
    height a b c (nxt i) + Order a b c i = mass a b c i := by
  have e : Order a b c i = mass a b c i + mass a b c (nxt i) - b := rfl
  have pos := (F.price i).1
  unfold height
  omega

theorem mainPos (i : Fin (expected a b c)) (hi : F.isTail i = false) : 0 < F.ordinal i := by
  simp [ordinal,hi]

def MainLabels (i : Fin a) (h : Fin (F.ps i).length) {p : ℕ}
    (J : Fin p ↪ Fin (mass a b c i)) : Prop :=
  (part (ps:=F.ps) ⟨i,h⟩).main = p ∧
  ∀ v, F.isTail (F.ownerMark i (J v)) = false ∧
    F.grp (F.ownerMark i (J v)) = ⟨i,h⟩ ∧ F.ordinal (F.ownerMark i (J v)) = v.val+1

theorem mainLabelsOfReads (i : Fin a) (h : Fin (F.ps i).length) {p : ℕ}
    (J : Fin p ↪ Fin (mass a b c i)) (hp : ((F.ps i).get h).main=p)
    (r : ∀ v, F.Reads i h (J v) v.val) : F.MainLabels i h J := by
  refine ⟨hp,?_⟩
  intro v
  obtain ⟨gr,ord⟩:=r v
  have sz : (part (F.grp (F.ownerMark i (J v)))).main = p := by rw [gr];exact hp
  have t : F.isTail (F.ownerMark i (J v)) = false := by
    simp only [isTail,decide_eq_false_iff_not,sz,ord]
    exact Nat.not_le_of_gt v.isLt
  exact ⟨t,gr,by simp [ordinal,t,ord]⟩

theorem mainCover (i : Fin a) (h : Fin (F.ps i).length) {p : ℕ}
    (J : Fin p ↪ Fin (mass a b c i)) (r : F.MainLabels i h J) (l : Fin (mass a b c i)) :
    l∈Set.range J ↔ F.isTail (F.ownerMark i l)=false ∧ F.grp (F.ownerMark i l)=⟨i,h⟩ := by
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨(r.2 v).1,(r.2 v).2.1⟩
  rintro ⟨t,gr⟩
  have low:=F.mainPos _ t
  have high:=F.mainOrdinal _ t
  rw [gr,r.1] at high
  let v:Fin p:=⟨F.ordinal (F.ownerMark i l)-1,by omega⟩
  refine ⟨v,(F.ownerMark i).injective (F.labelInjective _ _ ((r.2 v).2.1.trans gr.symm)
    ((r.2 v).1.trans t.symm) ((r.2 v).2.2.trans ?_))⟩
  dsimp [v]; omega

theorem mainSelected (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (i g : Fin a) (room : mass a b c (nxt i) ≤ b) (h : Fin (F.ps i).length)
    {p : ℕ} (J : Fin p ↪ Fin (mass a b c i)) (r : F.MainLabels i h J)
    (fit : Order a b c i+1≤p) (u : Fin p) (q : Fin (Order a b c i))
    (direction : F.recipient (F.ownerMark i (J (min u (trueMainPacketChosenDec25 fit u q)))) = g) :
    box (axis g) (rawY t (F.ownerMark i (J (trueMainPacketChosenDec25 fit u q))))
      (rawZ t (F.ownerMark i (J u))) ∈ F.space t := by
  let d:=Order a b c i
  let rnk:=height a b c (nxt i)
  let D:=F.ownerMark i
  let N:=F.ownerMark (nxt i)
  let v:=trueMainPacketChosenDec25 fit u q
  let U:=D (J u)
  let V:=D (J v)
  have eq:=F.adjacentMass i room
  let K : Fin rnk ⊕ Fin d ≃ Fin (mass a b c i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; exact eq)
  obtain ⟨P,split,spark⟩:=common_quotient (rawY t) raw.1 N D room (F.adjacentInj i) K
  obtain ⟨w,kernel,one,support⟩:=true_main_packet_global_kernel_has_selected_later_support_dec25
    _ spark eq J fit u q
  have ne : V ≠ U := fun e => true_main_chosen_ne_self_dec25 fit u q (J.injective (D.injective e))
  have later (l : Fin (mass a b c i)) (n : l≠J v) (s : w l≠0) (a0 : F.isTail (D l)=false)
      (gr : F.grp (D l) = F.grp U) (dif : D l ≠ U) : F.ordinal V < F.ordinal (D l) := by
    obtain ⟨z,rfl⟩ := (F.mainCover i h J r l).mpr ⟨a0,gr.trans (r.2 u).2.1⟩
    have le : v.val < z.val := support z (fun e=>dif (congrArg (D ∘ J) e))
      (fun e=>n (congrArg J e)) s
    exact lt_of_eq_of_lt (r.2 v).2.2 (lt_of_lt_of_eq (Nat.succ_lt_succ le) (r.2 z).2.2.symm)
  let E:ListOf (expected a b c) a:=fun j=>axis (F.recipient j)
  have paid:=original_main_selected_on_global_mark_chart_dec25 F.X (rawY t) (rawZ t) F.Xnext
    F.grp (fun G=>(part G).main) (fun G=>(part G).tail) F.isTail F.ordinal 16 (by decide)
    (fun G=>(F.tailBounds G).1) (fun G=>(F.tailBounds G).2) E F.center F.centerIff
    F.mainOrdinal F.tailOrdinal F.labelInjective U (r.2 u).1 D N P split
    (fun l=>(F.ownAxis (nxt i) l).trans (F.nextAxis i (J u)).symm)
    (fun l=>(F.ownAxis i l).trans (F.ownAxis i (J u)).symm)
    (fun l=>(F.nextAxis i l).trans (F.nextAxis i (J u)).symm)
    w kernel (J v) (r.2 v).1 ((r.2 v).2.1.trans (r.2 u).2.1.symm) ne one later
  change box (if F.ordinal U < F.ordinal V then -E U else -E V)
    (rawY t V) (rawZ t U) ∈ F.space t at paid
  have dirs : (if F.ordinal U < F.ordinal V then -E U else -E V) = -axis g := by
    have ou : F.ordinal U = u.val+1 := (r.2 u).2.2
    have ov : F.ordinal V = v.val+1 := (r.2 v).2.2
    change F.recipient (D (J (min u v))) = g at direction
    split
    · rw [min_eq_left (show u ≤ v from Fin.le_def.mpr (by omega))] at direction
      exact congrArg (fun x => -axis x) direction
    rw [min_eq_right (show v ≤ u from Fin.le_def.mpr (by omega))] at direction
    exact congrArg (fun x => -axis x) direction
  rw [dirs,←neg_one_smul ℂ (axis g),box_smul,neg_one_smul] at paid
  exact (F.space t).neg_mem_iff.mp paid
#print axioms mainSelected
end
end RectangularH3.V24Central.Frame738

/- From V24Read.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
variable (F : Frame738 a b c)
abbrev SplitMark (a b c : ℕ) (i : Fin a) :=
  Fin (Order a b c i+1) ⊕ Fin (Order a b c i) ↪ Fin (mass a b c i)

def TerminalLabels (i : Fin a) (h : Fin (F.ps i).length)
    (T : Fin (Order a b c i) ↪ Fin (mass a b c i)) : Prop :=
  (part (ps:=F.ps) ⟨i,h⟩).tail = Order a b c i ∧
  ∀ v, F.isTail (F.ownerMark i (T v)) = true ∧
    F.grp (F.ownerMark i (T v)) = ⟨i,h⟩ ∧ F.ordinal (F.ownerMark i (T v)) = v.val+1

theorem terminalCover (i : Fin a) (h : Fin (F.ps i).length)
    (T : Fin (Order a b c i) ↪ Fin (mass a b c i)) (r : F.TerminalLabels i h T)
    (l : Fin (mass a b c i)) (t : F.isTail (F.ownerMark i l)=true)
    (gr : F.grp (F.ownerMark i l)=⟨i,h⟩) : ∃ v, T v=l := by
  obtain ⟨low,high⟩:=F.tailOrdinal _ t
  rw [gr,r.1] at high
  let v:Fin (Order a b c i):=⟨F.ordinal (F.ownerMark i l)-1,by omega⟩
  refine ⟨v,(F.ownerMark i).injective (F.labelInjective _ _ ((r.2 v).2.1.trans gr.symm)
    ((r.2 v).1.trans t.symm) ((r.2 v).2.2.trans ?_))⟩
  dsimp [v]; omega

theorem readDirection (i : Fin a) (h : Fin (F.ps i).length)
    (v : Fin (mass a b c i)) (j : ℕ) (r : F.Reads i h v j) :
    F.recipient (F.ownerMark i v) = sendTo i (((F.ps i).get h).which j) := by
  unfold recipient
  rw [r.1,r.2]
  rfl

theorem splitLabels (g i : Fin a) (M : SplitMark a b c i)
    (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
    (w : F.SplitWitness g i M side) :
    ∃ h, F.MainLabels i h (Function.Embedding.inl.trans M) ∧
      F.TerminalLabels i h (Function.Embedding.inr.trans M) ∧
      (∀ j, side (.inl j)=true →
        F.recipient (F.ownerMark i (M (.inl j.castSucc)))=g) ∧
      (∀ j, side (.inr j)=true →
        F.recipient (F.ownerMark i (M (.inr j)))=g) := by
  obtain ⟨h,u,v,ne,s,hp,r,pay⟩:=w
  let d:=Order a b c i
  have main (j : Fin (d+1)) : F.Reads i h (M (.inl j)) j.val := r (.inl j)
  have tail (j : Fin d) : F.Reads i h (M (.inr j)) (d+1+j.val) := r (.inr j)
  have dir (z) (hz : side z=true) : sendTo i (if s z then u else v) = g := by
    rcases pay with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [if_pos hz]
    simp only [Bool.not_eq_true'] at hz
    rw [hz,if_neg (by decide : ¬false=true)]
  refine ⟨h,F.mainLabelsOfReads i h _ (by rw [hp];rfl) main,⟨by change ((F.ps i).get h).tail = _;rw [hp];rfl,?_⟩,?_,?_⟩
  · intro j
    obtain ⟨gr,q⟩:=tail j
    have sz : (part (F.grp (F.ownerMark i (M (.inr j))))).main=d+1 := by
      rw [gr];change ((F.ps i).get h).main = _;rw [hp];rfl
    have t : F.isTail (F.ownerMark i (M (.inr j)))=true := by
      simp only [isTail,decide_eq_true_eq,sz,q]
      omega
    refine ⟨t,gr,?_⟩
    change F.ordinal (F.ownerMark i (M (.inr j)))=j.val+1
    simp only [ordinal,t,if_true,sz,q];omega
  · intro j x
    rw [F.readDirection _ _ _ _ (main j.castSucc),hp]
    simp only [Piece.which,Fin.val_castSucc,dif_pos j.isLt]
    exact dir _ x
  intro j x
  rw [F.readDirection _ _ _ _ (tail j),hp]
  have f : ¬ d+1+j.val < d := by omega
  have p : d < d+1+j.val ∧ d+1+j.val<2*d+1 := by omega
  simp only [Piece.which,d,dif_neg f,dif_pos p]
  have e : (⟨d+1+j.val-d-1,by omega⟩ : Fin d) = j := Fin.ext (by dsimp;omega)
  rw [e]
  exact dir _ x
#print axioms splitLabels
open Matrix MvPolynomial

def AtEval (t : Chart738 a b c → ℂ) (g i : Fin a) {n : ℕ} (ev : Eval a b c i n) : Prop :=
  ∀ C : RealOriginalBlockRecipe1225 (mass a b c i) (height a b c (nxt i)) n,
    recipeReadsItsActualLabels1225 ev C →
    ∀ v : trueBlockRawPivotParams1225 (b:=b) (s:=mass a b c (nxt i)) C,
    trueBlockRawPivotsActuallyDisjoint1225 (b:=b) (s:=mass a b c (nxt i)) C v →
    ∀ j : Fin n, originalComponentEmbed735 g
      (((trueBlockRawPolynomial1225 (b:=b) (c:=c) (F.ownerMark i) (F.ownerMark (nxt i))
        (F.ownerMark i (actualEvaluationAnchor1225 ev)) C v).map (eval t)) j) ∈ F.space t

variable (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (g i : Fin a) (room : mass a b c (nxt i) ≤ b)

theorem extraEval (v : Fin (mass a b c i)) : F.AtEval t g i (.extra v) := by
  intro C key
  subst C
  rintro ⟨⟩ _ j
  rw [each_raw_coordinate_recipe_is_exactly_its_original_box1225]
  exact F.commonMem t (F.ownerMark i v) (axis g)

include raw room in
theorem wholeEval {p : ℕ} (lb : Order a b c i+1≤p) (ub : p≤2*Order a b c i+1)
    (J : Fin p ↪ Fin (mass a b c i)) (v : Fin p) (h : Fin (F.ps i).length) (u : Fin 4)
    (hp : (F.ps i).get h=.full p lb ub u) (read : ∀ j,F.Reads i h (J j) j.val)
    (dest : g=sendTo i u) : F.AtEval t g i (.whole lb J v) := by
  intro C key
  obtain ⟨e,rfl⟩:=key
  rintro ⟨⟩ _ j
  rw [each_raw_coordinate_recipe_is_exactly_its_original_box1225]
  change box (axis g) (rawY t (F.ownerMark i (J (true_main_receiver_coordinate_embedding_dec25 lb v (e j)))))
    (rawZ t (F.ownerMark i (J v))) ∈ F.space t
  cases e j with
  | inl z => exact F.commonMem t (F.ownerMark i (J v)) (axis g)
  | inr q =>
    exact F.mainSelected t raw i g room h J (F.mainLabelsOfReads i h J (by rw [hp];rfl) read)
      lb v q (by rw [F.readDirection _ _ _ _ (read _),hp,dest];rfl)

include raw room in
theorem mixedMainEval (M : SplitMark a b c i)
    (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
    (u : Fin (Order a b c i+1)) (w : F.SplitWitness g i M side) :
    F.AtEval t g i (.main side (Function.Embedding.inl.trans M) u) := by
  obtain ⟨h,r,_,pay,_⟩:=F.splitLabels g i M side w
  let J : Fin (Order a b c i+1) ↪ Fin (mass a b c i) := Function.Embedding.inl.trans M
  intro C key
  obtain ⟨e,rfl⟩:=key
  rintro ⟨⟩ _ j
  rw [each_raw_coordinate_recipe_is_exactly_its_original_box1225]
  change box (axis g) (rawY t (F.ownerMark i (J (actualSelectedMainCoordinatesWithTheTrueEvaluation1225 side u (e j)))))
    (rawZ t (F.ownerMark i (J u))) ∈ F.space t
  cases e j with
  | inl z => exact F.commonMem t (F.ownerMark i (J u)) (axis g)
  | inr z =>
    let v:=actualSelectedMainCoordinatesWithTheTrueEvaluation1225 side u (.inr z)
    have nv:v≠u:=(actualSelectedMainOtherSource1225 side u z).property
    obtain ⟨q,hq⟩:=supervised_special_main_other_is_one_of_the_true_chosen_d1225 u v nv
    have p:= (original_slot_coordinate_and_terminal_labels_still_read_the_same_actual_arms1225 side).1 u z
    have ord:=tiny_main_actual_receiver_label_dec25 z.val.val
    rw [←p] at ord
    have m : min u v = z.val.val.1.castSucc := Fin.ext ord
    have claim:=F.mainSelected t raw i g room h J r (Nat.le_refl _) u q
      (by rw [hq,m]; exact pay _ z.val.property)
    rw [hq] at claim
    exact claim
#print axioms extraEval
#print axioms wholeEval
#print axioms mixedMainEval
end
end RectangularH3.V24Central.Frame738

/- From V24TermResidual.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 450000
variable {a b c : ℕ}
open Matrix MvPolynomial
theorem terminalResidual {m s dd ee : ℕ}
    (F : Frame738 a b c) (p : Chart738 a b c → ℂ)
    (i : Fin (expected a b c)) (ti : F.isTail i=true)
    (donor : Fin m→Fin (expected a b c)) (next : Fin s→Fin (expected a b c))
    (ep : Fin s ↪ Fin b) (ef : Fin (b-s) ↪ Fin b)
    (wp : Fin (b-s) ↪ Fin m) (wf : Fin dd ↪ Fin m) (h : Fin dd) (g : Fin a)
    (dir : F.recipient i=g)
    (hn : ∀ l,F.X (next l)=F.Xnext i)
    (hx : ∀ l,F.X (donor l)=F.X i)
    (hf : ∀ l,F.Xnext (donor l)=F.Xnext i)
    (split : QuotientSplit (labels (rawY p) next) (originalPolyOwnerF735 ep ef (labels (rawY p) next)))
    (delta : ℂ)
    (kernel : originalPolyOwnerW735 wp wf (labels (rawY p) donor)
      (originalPolyOwnerF735 ep ef (labels (rawY p) next)) *
      (labels (rawY p) donor * originalPolyOwnerF735 ep ef (labels (rawY p) next))=0)
    (free : (originalPolyOwnerW735 wp wf (labels (rawY p) donor)
      (originalPolyOwnerF735 ep ef (labels (rawY p) next))).submatrix id wf =
      delta • (1:Matrix (Fin dd) (Fin dd) ℂ))
    (early : Fin ee ↪ Fin dd)
    (apart : ∀ j, early j≠h)
    (cover : ∀ l, F.isTail (donor l)=true → F.grp (donor l)=F.grp i →
      F.ordinal (donor l)<F.ordinal i → ∃ j,wf (early j)=l) :
    let main:=Finset.univ.filter (fun l=>F.isTail (donor l)=false ∧ F.center (donor l)=F.center i)
    originalComponentEmbed735 g (fun v=>eval p (rawMarkedReceiverPolynomial1225
      donor next ep ef wp wf i (.terminal h main) v))∈F.space p := by
  let G:=originalPolyOwnerF735 ep ef (labels (rawY p) next)
  let W:=originalPolyOwnerW735 wp wf (labels (rawY p) donor) G
  obtain ⟨vec,zero,_⟩:=original_free_block_gives_terminal_kernel_and_earlier_zero_dec25
    _ W wf delta kernel free h early apart
  have past (l : Fin m) (ht : F.isTail (donor l)=true)
      (hg : F.grp (donor l)=F.grp i) (ho : F.ordinal (donor l)<F.ordinal i) :
      W h l=0 := by
    obtain ⟨j,rfl⟩:=cover l ht hg ho
    exact zero j
  let E : ListOf (expected a b c) a:=fun j=>axis (F.recipient j)
  have paid:=original_terminal_residual_on_global_mark_chart_dec25 F.X (rawY p) (rawZ p)
    F.Xnext F.grp (fun u=>(part u).main) (fun u=>(part u).tail) F.isTail F.ordinal 16
    (by decide) E F.center F.centerIff F.mainOrdinal F.tailOrdinal F.labelInjective
    i ti donor next G split hn hx hf (W h) vec past
  have ed : E i=axis g := congrArg axis dir
  rw [ed] at paid
  dsimp only
  rw [tiny_raw_terminal_embeds_on_original_axis_dec25]
  rw [Finset.sum_filter]
  simp only [smul_ite,smul_zero] at paid
  exact paid
#print axioms terminalResidual
end
end RectangularH3.V24Central.Frame738

/- From V24Earlier.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
variable (F : Frame738 a b c)
theorem earlierTerminal (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (i g : Fin a) (room : mass a b c (nxt i) ≤ b) (h : Fin (F.ps i).length)
    (T : Fin (Order a b c i) ↪ Fin (mass a b c i)) (r : F.TerminalLabels i h T)
    (u v : Fin (Order a b c i)) (earlier : v.val < u.val)
    (direction : F.recipient (F.ownerMark i (T v)) = g) :
    box (axis g) (rawY t (F.ownerMark i (T v))) (rawZ t (F.ownerMark i (T u))) ∈ F.space t := by
  let d:=Order a b c i
  let rnk:=height a b c (nxt i)
  let D:=F.ownerMark i
  let N:=F.ownerMark (nxt i)
  let U:=D (T u)
  let V:=D (T v)
  have eq:=F.adjacentMass i room
  let K : Fin rnk ⊕ Fin d ≃ Fin (mass a b c i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; exact eq)
  obtain ⟨P,split,spark⟩:=common_quotient (rawY t) raw.1 N D room (F.adjacentInj i) K
  obtain ⟨w,kernel,support⟩:=original_kernel_prescribe_every_actual_selected_coordinate_dec25
    _ spark eq T (Pi.single v 1)
  have ord : F.ordinal V < F.ordinal U :=
    lt_of_eq_of_lt (r.2 v).2.2 (lt_of_lt_of_eq (Nat.succ_lt_succ earlier) (r.2 u).2.2.symm)
  have one : w (T v) = 1 := by rw [support,Pi.single_eq_same]
  have later (l : Fin (mass a b c i)) (n : l≠T v) (s : w l≠0) (a0 : F.isTail (D l)=true)
      (gr : F.grp (D l) = F.grp U) (_ : D l ≠ U) : F.ordinal V < F.ordinal (D l) := by
    obtain ⟨z,rfl⟩ := F.terminalCover i h T r l a0 (gr.trans (r.2 u).2.1)
    have nz : z ≠ v := fun e=>n (congrArg T e)
    exact (s ((support z).trans (Pi.single_eq_of_ne nz _))).elim
  let E:ListOf (expected a b c) a:=fun j=>axis (F.recipient j)
  have paid:=original_earlier_terminal_on_global_mark_chart_dec25 F.X (rawY t) (rawZ t) F.Xnext
    F.grp (fun G=>(part G).main) (fun G=>(part G).tail) F.isTail F.ordinal 16 (by decide)
    E F.center F.centerIff F.mainOrdinal F.tailOrdinal F.labelInjective U (r.2 u).1 D N P split
    (fun l=>(F.ownAxis (nxt i) l).trans (F.nextAxis i (T u)).symm)
    (fun l=>(F.ownAxis i l).trans (F.ownAxis i (T u)).symm)
    (fun l=>(F.nextAxis i l).trans (F.nextAxis i (T u)).symm)
    w kernel (T v) (r.2 v).1 ((r.2 v).2.1.trans (r.2 u).2.1.symm) ord one later
  change -box (axis (F.recipient (F.ownerMark i (T v)))) (rawY t V) (rawZ t U) ∈ F.space t at paid
  rw [direction] at paid
  exact (F.space t).neg_mem_iff.mp paid
#print axioms earlierTerminal
end
end RectangularH3.V24Central.Frame738

/- From V24Transfers.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
variable (F : Frame738 a b c)
open Matrix MvPolynomial

theorem terminalRead (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (g i : Fin a) (room : mass a b c (nxt i) ≤ b)
    (M : SplitMark a b c i) (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
    (w : F.SplitWitness g i M side) (u : Fin (Order a b c i))
    (ep : Fin (mass a b c (nxt i)) ↪ Fin b)
    (ef : Fin (height a b c (nxt i)) ↪ Fin b) (sep : ∀ x y,ep x≠ef y)
    (wp : Fin (height a b c (nxt i)) ↪ Fin (mass a b c i))
    (wf : Fin (Order a b c i) ↪ Fin (mass a b c i)) (sw : ∀ x y,wp x≠wf y)
    (early : Fin u.val ↪ Fin (Order a b c i))
    (resid : Fin (Order a b c i-u.val) ↪ Fin (Order a b c i))
    (actual : ∀ j,wf (early j)=M (.inr ⟨j.val,lt_trans j.isLt u.isLt⟩))
    (apart : ∀ x y,early x≠resid y) :
    let T:=Function.Embedding.inr.trans M
    let J:=Function.Embedding.inl.trans M
    let coords:=(originalTerminalEarlierWithAnchor1225 u).trans T
    let D:=F.ownerMark i
    let N:=F.ownerMark (nxt i)
    ∀ v:Unit⊕ActualSelectedTermAt1225 side u,
      originalComponentEmbed735 g (fun x=>eval t (rawMarkedReceiverPolynomial1225 D N ep ef wp wf
        (D (T u)) (selectedTerminalKeyAtRealRow1225 coords J resid
          (actualSelectedTerminalOriginalCoefficientLabels1225 side u v)) x))∈F.space t := by
  intro T J coords D N
  obtain ⟨h,r,term,_,pay⟩:=F.splitLabels g i M side w
  obtain ⟨split,_,_,kernel,free⟩:=raw.2 _ _ _ D N (F.adjacentInj i) ep ef sep wp wf sw
  let earlier:=fun j : Fin u.val => (⟨j.val,lt_trans j.isLt u.isLt⟩ : Fin (Order a b c i))
  have cover (l : Fin (mass a b c i)) (ht : F.isTail (D l)=true)
      (hg : F.grp (D l)=F.grp (D (T u))) (ho : F.ordinal (D l)<F.ordinal (D (T u))) :
      ∃ j,wf (early j)=l := by
    obtain ⟨z,rfl⟩:=F.terminalCover i h T term l ht (hg.trans (term.2 u).2.1)
    have lt : z.val < u.val := Nat.lt_of_succ_lt_succ
      (lt_of_eq_of_lt (term.2 z).2.2.symm (lt_of_lt_of_eq ho (term.2 u).2.2))
    exact ⟨⟨z.val,lt⟩,actual _⟩
  have main : (Finset.univ.filter fun l=>l∈Set.range J) =
      Finset.univ.filter (fun l=>F.isTail (D l)=false ∧ F.center (D l)=F.center (D (T u))) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,F.centerIff]
    rw [show F.grp (D (T u)) = ⟨i,h⟩ from (term.2 u).2.1]
    exact F.mainCover i h J r l
  rintro (⟨⟩|z)
  · change originalComponentEmbed735 g (fun x=>eval t (rawMarkedReceiverPolynomial1225 D N ep ef wp wf
      (D (T u)) (.coordinate (T u)) x))∈_
    rw [tiny_raw_coordinate_embeds_on_original_axis_dec25]
    exact F.commonMem t _ _
  let key:=chosenTerminalEvalPhysicalKey1225 side u z
  obtain ⟨eq,code⟩:=(original_slot_coordinate_and_terminal_labels_still_read_the_same_actual_arms1225 side).2 u z
  have dir : F.recipient (D (T (tinyTerminalOriginalAtEvalDec25 u key).1))=g := by
    unfold key;rw [eq];exact pay _ z.val.property
  rw [code]
  change originalComponentEmbed735 g (fun x=>eval t (rawMarkedReceiverPolynomial1225 D N ep ef wp wf
    (D (T u)) (selectedTerminalKeyAtRealRow1225 coords J resid ((Equiv.sumAssoc Unit _ _).symm (.inr key))) x))∈_
  cases hk:key with
  | inl j=>
    rw [hk] at dir
    change originalComponentEmbed735 g (fun x=>eval t (rawMarkedReceiverPolynomial1225 D N ep ef wp wf
      (D (T u)) (.coordinate (T (earlier j))) x))∈_
    rw [tiny_raw_coordinate_embeds_on_original_axis_dec25]
    exact F.earlierTerminal t raw i g room h T term u (earlier j) j.isLt dir
  | inr j=>
    rw [hk] at dir
    change originalComponentEmbed735 g (fun x=>eval t (rawMarkedReceiverPolynomial1225 D N ep ef wp wf
      (D (T u)) (.terminal (resid j) (Finset.univ.filter fun l=>l∈Set.range J)) x))∈_
    rw [main]
    exact F.terminalResidual t (D (T u)) (term.2 u).1 D N ep ef wp wf (resid j) g dir
      (fun l=>(F.ownAxis (nxt i) l).trans (F.nextAxis i (T u)).symm)
      (fun l=>(F.ownAxis i l).trans (F.ownAxis i (T u)).symm)
      (fun l=>(F.nextAxis i l).trans (F.nextAxis i (T u)).symm)
      split _ kernel free early (fun l=>apart l j) cover
#print axioms terminalRead

theorem terminalEval (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (g i : Fin a) (room : mass a b c (nxt i) ≤ b)
    (eq : height a b c (nxt i)+Order a b c i=mass a b c i)
    (M : SplitMark a b c i) (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
    (u : Fin (Order a b c i)) (w : F.SplitWitness g i M side) :
    F.AtEval t g i (.term eq side M u) := by
  intro C key
  obtain ⟨wp,wf,early,resid,sw,_,perm,actual,_,apart,rfl⟩:=key
  intro uv separated j
  exact F.terminalRead t raw g i room M side w u uv.1 uv.2 separated wp wf sw
    early resid actual apart (perm j)

theorem genuineEval (t : Chart738 a b c → ℂ) (raw : sameRawOriginalKernelDataAt1225 t)
    (g i : Fin a) (room : mass a b c (nxt i) ≤ b) {n : ℕ}
    (ev : Eval a b c i n) (genuine : F.Genuine g i n ev) :
    F.AtEval t g i ev := by
  cases genuine with
  | extra v => exact F.extraEval t g i v
  | whole lb ub J v h u hp read dest => exact F.wholeEval t raw g i room lb ub J v h u hp read dest
  | main M side u w => exact F.mixedMainEval t raw g i room M side u w
  | term eq M side u w => exact F.terminalEval t raw g i room eq M side u w

theorem admissibleAuth (room : ∀ i,mass a b c i ≤ b) : F.Admissible F.Auth := by
  intro t raw g D auth
  obtain ⟨i,n,ev,B,ge,read,rfl⟩:=auth
  exact F.genuineEval t raw g i (room (nxt i)) ev ge B read
#print axioms terminalEval
#print axioms genuineEval
#print axioms admissibleAuth
end
end RectangularH3.V24Central.Frame738

/- From V24Pieces.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 450000
variable {a b c : ℕ}
theorem lower_mass (ha : 25≤a) (wide : Width4 a b c) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (g i : Fin a) : height a b c g≤mass a b c i := by
  obtain ⟨_,v,_,pts,_,_⟩:=data4 ha wide lo cap
  have hi : expected a b c/a ≤ mass a b c i := (pts i).2.2.1
  have hg : expected a b c/a ≤ mass a b c g := (pts g).2.2.1
  change 1≤2*(expected a b c/a)-b at v
  unfold height
  omega

theorem mass_height (ha : 25≤a) (wide : Width4 a b c) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (i : Fin a) : height a b c (nxt i)+Order a b c i=mass a b c i := by
  have h:=mass_bound ha wide lo cap (nxt i)
  have k:=lower_mass ha wide lo cap (nxt i) i
  unfold height at k ⊢
  change _ + (mass a b c i+mass a b c (nxt i)-b)=_
  omega

theorem onSplit (F : Frame738 a b c) (g i : Fin a)
    (dim : height a b c (nxt i)+Order a b c i=mass a b c i)
    (r : Fin (2*Order a b c i+1) ↪ Fin (mass a b c i))
    (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
    (hp : F.SplitWitness g i ((actualSplitEvalEquiv1225 _).toEmbedding.trans r) side)
    (x : Fin (2*Order a b c i+1)) :
    ∃ ev : Eval a b c i (1+actualSingleSplitPerMarkArms1225 side x),
      F.Genuine g i _ ev ∧ actualEvaluationAnchor1225 ev=r x ∧
      actualPhysicalSupportOfPacketEval1225 ev ⊆ Set.range r := by
  obtain ⟨u,rfl⟩:=(actualSplitEvalEquiv1225 _).surjective x
  unfold actualSingleSplitPerMarkArms1225
  rw [(actualSplitEvalEquiv1225 _).symm_apply_apply]
  cases u with
  | inl z =>
    refine ⟨_,.main _ side z hp,rfl,?_⟩
    rintro _ ⟨v,rfl⟩
    exact ⟨actualSplitEvalEquiv1225 _ (.inl v),rfl⟩
  | inr z =>
    refine ⟨_,.term dim _ side z hp,rfl,?_⟩
    rintro _ ⟨v,rfl⟩
    exact ⟨actualSplitEvalEquiv1225 _ v,rfl⟩

theorem actualPiece (F : Frame738 a b c) (g i : Fin a)
    (dim : height a b c (nxt i)+Order a b c i=mass a b c i)
    (h : Fin (F.ps i).length) (p : Piece (Order a b c i))
    (hp : (F.ps i).get h=p)
    (dir : Fin 4) (dest : g=sendTo i dir)
    (r : Fin (p.row dir).size ↪ Fin (mass a b c i))
    (read : ∀ j,F.Reads i h (r j) j.val)
    (x : Fin (p.row dir).size) :
    ∃ ev : Eval a b c i (1+(p.row dir).arms x),
      F.Genuine g i _ ev ∧ actualEvaluationAnchor1225 ev=r x ∧
      actualPhysicalSupportOfPacketEval1225 ev ⊆ Set.range r := by
  have ex (m : ℕ) (f : Fin m ↪ Fin (mass a b c i)) (v : Fin m) :
      ∃ ev : Eval a b c i (1+0), F.Genuine g i _ ev ∧ actualEvaluationAnchor1225 ev=f v ∧
      actualPhysicalSupportOfPacketEval1225 ev ⊆ Set.range f := by
    refine ⟨_,.extra (f v),rfl,?_⟩
    exact Set.singleton_subset_iff.mpr ⟨v,rfl⟩
  cases p with
  | full q lb ub j =>
    simp only [Piece.row]
    by_cases e : dir=j
    · subst dir
      rw [if_pos rfl]
      exact ⟨_,.whole lb ub r x h j hp read dest,rfl,Set.Subset.rfl⟩
    rw [if_neg e]
    exact ex _ r x
  | split u v ne s =>
    simp only [Piece.row]
    by_cases e : dir=u
    · subst dir
      rw [if_pos rfl]
      exact F.onSplit g i dim r s ⟨h,u,v,ne,s,hp,fun j=>read _,Or.inl ⟨dest,rfl⟩⟩ x
    rw [if_neg e]
    by_cases e' : dir=v
    · subst dir
      rw [if_pos rfl]
      exact F.onSplit g i dim r _ ⟨h,u,v,ne,s,hp,fun j=>read _,Or.inr ⟨dest,rfl⟩⟩ x
    rw [if_neg e']
    exact ex _ r x
#print axioms actualPiece
end
end RectangularH3.V24Central.Frame738

/- From V24Catalog.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 450000
variable {a b c : ℕ}
abbrev Marks (a b c : ℕ) := (i:Fin a) × Fin (mass a b c i)
def roster (F : Frame738 a b c) : Marks a b c ≃ Fin (expected a b c) :=
  Equiv.ofBijective (fun p:Marks a b c=>F.ownerMark p.1 p.2) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have e : i=j := by
        by_contra hn
        exact F.mark_ne hn x y h
      subst j
      have : x=y := (F.ownerMark i).injective h
      subst y
      rfl
    · intro x
      obtain ⟨p,h⟩:=(F.in_owner (F.owner x) x).mpr rfl
      exact ⟨⟨F.owner x,p⟩,h⟩)

theorem pair_roster (F : Frame738 a b c) (g : Fin a) :
    (actualPairOfOwnerFibres1225 (fun i=>Fin (mass a b c i)) g (prior g)
      (F.pair_ne g)).trans F.roster.toEmbedding=F.bothMarks g := by
  ext (x|x) <;> rfl

abbrev jOwner (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) :=
  (F.reserveGrp g t).1

def column (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) :
    Fin (F.len g t) ↪ Fin (mass a b c (F.jOwner g t)) where
  toFun x := F.localFin _ ⟨(F.reserveGrp g t).2,(F.pinLabel g ⟨t,x⟩).2⟩
  inj' := by
    intro x y h
    have h' := (F.localFin _).injective h
    have e : (F.pinLabel g ⟨t,x⟩).2=(F.pinLabel g ⟨t,y⟩).2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h').2
    have e':=congrArg Fin.val e
    exact Fin.ext e'

theorem column_mark (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g))
    (x : Fin (F.len g t)) :
    F.ownerMark (F.jOwner g t) (F.column g t x) = (F.pin g ⟨t,x⟩).1 :=
  F.local_to_mark _ ⟨(F.reserveGrp g t).2,(F.pinLabel g ⟨t,x⟩).2⟩

theorem column_reads (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g))
    (x : Fin (F.len g t)) :
    F.Reads (F.jOwner g t) (F.reserveGrp g t).2 (F.column g t x) x.val := by
  unfold Reads
  rw [F.column_mark]
  change (F.e.symm (F.e (F.pinLabel g ⟨t,x⟩))).1=_ ∧
    (F.e.symm (F.e (F.pinLabel g ⟨t,x⟩))).2.val=_
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem occupied (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a)
    (t : Fin (F.batches g)) (x : Fin (F.len g t)) (i : Fin a) (eq : i=F.jOwner g t) :
    ∃ ev : Eval a b c i (1+F.arms g t x),
      F.Genuine g i _ ev ∧
      F.ownerMark i (actualEvaluationAnchor1225 ev)=(F.pin g ⟨t,x⟩).1 ∧
      ∀ y∈actualPhysicalSupportOfPacketEval1225 ev,
        ∃ v:Fin (F.len g t), (F.pin g ⟨t,v⟩).1=F.ownerMark i y := by
  subst i
  obtain ⟨ev,ok,anc,supp⟩:=F.actualPiece g (F.jOwner g t) (mass_height ha wide lo cap _)
    (F.reserveGrp g t).2 (part (F.reserveGrp g t)) rfl (F.idx g t).1
    (donor_returns g _).symm (F.column g t) (F.column_reads g t) x
  refine ⟨ev,ok,(congrArg _ anc).trans (F.column_mark g t x),?_⟩
  intro y hy
  obtain ⟨v,rfl⟩:=supp hy
  exact ⟨v,(F.column_mark g t v).symm⟩

variable [NeZero a]

abbrev rev (g : Fin a) (j : Fin (a-2)) := receiverReverseTag1225 g j.succ
abbrev prev (g : Fin a) (j : Fin (a-2)) := receiverReverseTag1225 g j.castSucc

theorem allocated (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a)
    (t : Fin (F.batches g)) :
    ∃ j:Fin (a-2), ∀ x : Fin (F.len g t),
      ∃ ev : Eval a b c (rev g j) (1+F.arms g t x),
      F.Genuine g (rev g j) _ ev ∧
      F.ownerMark (rev g j) (actualEvaluationAnchor1225 ev)=(F.pin g ⟨t,x⟩).1 ∧
      ∀ y∈actualPhysicalSupportOfPacketEval1225 ev,
        ∃ v:Fin (F.len g t), (F.pin g ⟨t,v⟩).1=F.ownerMark (rev g j) y := by
  obtain ⟨left,right⟩:=F.donor_out g (F.idx g t).1
  obtain ⟨j,hj,_⟩:=original_strict_donor_slots_cover_exactly_the_unfixed_owners1225
    (by omega) g _ left right
  exact ⟨j,fun x=>F.occupied ha wide lo cap g t x _ hj⟩
#print axioms roster
#print axioms allocated
end
end RectangularH3.V24Central.Frame738

/- From V24FourBank.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {a b c : ℕ}
def describes (F : Frame738 a b c) (g i p : Fin a) (n : ℕ)
    (ev : ActualPacketEval1225 (mass a b c i) (height a b c p) n) : Prop :=
  ∀ B, recipeReadsItsActualLabels1225 ev B →
    F.Auth g ⟨mass a b c i,mass a b c p,n,F.ownerMark i,F.ownerMark p,
      F.ownerMark i (actualEvaluationAnchor1225 ev),B⟩

theorem describes_extra (F : Frame738 a b c) (g i p : Fin a) (e : nxt i=p)
    (x : Fin (mass a b c i)) : F.describes g i p 1 (.extra x) := by
  subst p
  exact fun B h=>⟨i,1,.extra x,B,.extra x,h,rfl⟩

theorem reserve_descriptor (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a)
    (t : Fin (F.batches g)) (x : Fin (F.len g t)) (i p : Fin a)
    (eq : i=F.jOwner g t) (ep : nxt i=p) :
    ∃ ev : ActualPacketEval1225 (mass a b c i) (height a b c p) (1+F.arms g t x),
      F.describes g i p _ ev ∧
      F.ownerMark i (actualEvaluationAnchor1225 ev)=(F.pin g ⟨t,x⟩).1 ∧
      ∀ y∈actualPhysicalSupportOfPacketEval1225 ev,
        ∃ v:Fin (F.len g t), (F.pin g ⟨t,v⟩).1=F.ownerMark i y := by
  subst p
  obtain ⟨ev,ok,anchor,supp⟩:=F.occupied ha wide lo cap g t x i eq
  exact ⟨ev,fun B h=>⟨i,_,ev,B,ok,h,rfl⟩,anchor,supp⟩

theorem bank (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : F.Bank g := by
  let _ : NeZero a:=⟨by omega⟩
  have ha' : 2≤a := by omega
  let M:=mass a b c
  let m:=fun j=>M (rev g j)
  let k:=fun j=>height a b c (prev g j)
  have succ (j) : nxt (rev g j)=prev g j :=
    (original_reverse_owner_order_has_its_actual_successor1225 g).2 j
  obtain ⟨Q,sl,room,fill,Z,_,split,hp,hf⟩:=F.physicalZ ha wide lo cap g
  let f:=fun s=>height a b c g-F.load g sl s
  have coord:=all_unchosen_original_filler_coordinates_come_from_the_actual_reverse_mark_chart1225
    ha' (mass a b c) F.roster g (F.pair_ne g) (R:=F.Reserved g) (S:=Fin (depth a b c g))
  rw [F.pair_roster g] at coord
  obtain ⟨lab,raw,row,ident,read,same,_⟩:=coord (F.pin g) f fill
  have tags (t : Fin (F.batches g)) : ∃ j:Fin (a-2), rev g j=F.jOwner g t := by
    obtain ⟨left,right⟩:=F.donor_out g (F.idx g t).1
    exact (original_strict_donor_slots_cover_exactly_the_unfixed_owners1225
      ha' g _ left right).exists
  choose j0 tags using tags
  choose ev auth anchor supp using fun t x=>
    F.reserve_descriptor ha wide lo cap g t x _ _ (tags t) (succ (j0 t))
  let allowed:Set (TrueSourceLabel1225 m k) :=
    {z | F.describes g (rev g z.1) (prev g z.1) z.2.1 z.2.2}
  let pins := (F.pin g).trans (Function.Embedding.subtype _)
  have anc (i x) : lab ⟨j0 i,actualEvaluationAnchor1225 (ev i x)⟩=pins ⟨i,x⟩ :=
    (ident _).trans (anchor i x)
  have sup (i x y) (hy : y∈actualPhysicalSupportOfPacketEval1225 (ev i x)) :
      ∃ v:Fin (F.len g i), pins ⟨i,v⟩=lab ⟨j0 i,y⟩ := by
    obtain ⟨v,hv⟩:=supp i x y hy
    exact ⟨v,hv.trans (ident ⟨j0 i,y⟩).symm⟩
  have free (u t) : Matrix.vecMul (Z (raw u t).val) Q=
      (1:Matrix (Fin (depth a b c g)) (Fin (depth a b c g)) ℂ) u := by
    rw [read u t]
    exact hf ⟨u,t⟩
  obtain ⟨I,fin,D,desc,rest⟩:=
    original_placed_F121_receiver_has_an_authentic_polynomial_for_every_named_recipe1225
      ha' g M F.roster.toEmbedding Z (mass_bound ha wide lo cap)
      (lower_mass ha wide lo cap g) (F.fixedMarks g) Q split
      lab (fun j x=>ident ⟨j,x⟩) (F.len g) sl (F.arms g) j0 ev pins anc sup room raw row
      same (fun i t=>hp ⟨i,t⟩) free allowed auth (fun j x=>F.describes_extra g _ _ (succ j) x)
  refine ⟨I,fin,D,?_,rest⟩
  intro z
  obtain ⟨j,n,e,B,ok,hB,hR⟩:=desc z
  rw [hR]
  exact ok B hB
#print axioms reserve_descriptor
#print axioms bank
end
end RectangularH3.V24Central.Frame738

/- From V24FrameGrid.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
noncomputable section
variable {a b c : ℕ}

/-- The common chart and all four types of rows on genuine marks suffice.
Each local bank is constructed on its own sample; all transfers take
place on one nonempty open set with the same fixed physical labels. -/
theorem Frame738.physicalRows (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : F.LocalRows :=
  F.rowsOfBanks (auth:=F.Auth) (F.bank ha wide lo cap)
    (F.admissibleAuth (Frame738.mass_bound ha wide lo cap))

/-- V24 §7.38, including the lower edge under the stated width condition. -/
theorem first4Grid (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨F⟩:=frame4 ha wide lo cap
  exact F.grid (F.physicalRows ha wide lo cap)

theorem frame738Grid (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : GridSpan a b c (expected a b c) :=
  first4Grid ha (width16 ha wide cap) lo cap

#print axioms first4Grid
/-- This example obstructs the two-list prescription but has the true rank. -/
theorem frame738Example : ¬twoAt 32 1537 1573 ∧ GridSpan 32 1537 1573 (expected 32 1537 1573) :=
  ⟨notTwo32,frame738Grid (by decide) (by decide) (by decide) (by decide)⟩

#print axioms Frame738.physicalRows
#print axioms frame738Grid
#print axioms frame738Example
end
end RectangularH3.V24Central
