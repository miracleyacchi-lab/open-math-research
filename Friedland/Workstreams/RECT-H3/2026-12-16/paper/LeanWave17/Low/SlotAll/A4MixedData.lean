import A4MixedMark
import A4SlotExtension

/-! Slice zero uses a single mixed receiver with the sum of the two
marks. Slice one uses two different spares. In each slice, perturb
one ordinary row of the second mark by the spare coordinate. -/
namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev OneTail (T : Type*) := Wide T Unit
def cell (u w : Fin 2) (i : T) : OneTail T := .inl (u,w,i)
def extra : OneTail T := .inr ()
def g : OneTail T → Fin 2 := wideGroup (fun _ => 0)
def tag : Tags (OneTail T) := Sum.elim
  (Sum.elim (fun p => p.2.1) (fun _ => 0)) (fun _ => 1)
def weight : Weight (OneTail T) := Sum.elim
  (Sum.elim (fun p => pAxis p.1) (fun _ _ => 1))
  (fun d => pAxis (flip d))

def row (w : Fin 2) (i₀ : T) (j : OneTail T) : OneTail T → ℂ :=
  j.elim
    (fun p => if p.2.1=flip w then pAxis (cell 1 p.1 p.2.2) else
      pAxis (cell 0 0 p.2.2) + pAxis (cell 0 1 p.2.2) +
      (if p.1=1 ∧ p.2.2=i₀ then pAxis extra else 0))
    (fun _ => if w=0 then pAxis extra + pAxis (cell 0 0 i₀)
      else pAxis extra + pAxis extra)

def values (w : Fin 2) (i₀ : T) : SharedVar (OneTail T) → ℂ :=
  Sum.elim (fun jp => row w i₀ jp.1 jp.2) (sharedV (tails w (fun _ _ => 0)))

def col (f : Fin 2 × OneTail T → ℂ) (u : Fin 2) (p : OneTail T) := f (u,p)

omit [Fintype T] [DecidableEq T] in
theorem mix_cell (f : Fin 2 × OneTail T → ℂ) (u w d : Fin 2) (i : T) :
    mix weight (pick d (some (cell u w i))) f = col f u := by
  funext p
  simp [mix,weight,pick,cell,pAxis,ite_mul,col]

omit [Fintype T] [DecidableEq T] in
theorem mix_spare (f : Fin 2 × OneTail T → ℂ) (d : Fin 2) :
    mix weight (pick d none) f = col f (flip d) := by
  funext p
  simp [mix,weight,pick,pAxis,ite_mul,col]

omit [Fintype T] [DecidableEq T] in
theorem mix_extra (f : Fin 2 × OneTail T → ℂ) :
    mix weight (pick 0 (some extra)) f = col f 0 + col f 1 := by
  funext p
  simp [mix,weight,pick,extra,Fin.sum_univ_two,col]

theorem transfer (d u w : Fin 2) (i i₀ : T) (f : OneTail T → ℂ)
    (s : Option (OneTail T) → ℂ) :
    markThird (mask g d (values w i₀)) s (some (cell u w i)) f =
    markThird (mask Prod.fst d (qParam w)) (s ∘ keep) (some (u,w,i)) (f ∘ Sum.inl) := by
  let V := mask g d (values w i₀)
  let U := mask (wideGroup (fun _ : Unit => 0)) d (tails (T:=T) w (fun _ _ => 0))
  have hv : sharedV V = sharedV U := rfl
  have h0 : sharedV U (some (cell u w i))=0 := by
    change qV w (some (u,w,i)) = 0
    exact if_neg (Ne.symm (flip_ne w))
  refine Eq.trans ?_ (core_third d u w (fun _ : Unit => 0) (fun _ _ => 0) i f s)
  change markThird V s (some (cell u w i)) f = markThird U s (some (cell u w i)) f
  unfold markThird
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hv,h0]
  by_cases hz : sharedV U j=0
  · simp [hz]
  have he : sharedRel V j=sharedRel U j := by
    cases j with
    | none => exact (hz rfl).elim
    | some p =>
      cases p with
      | inr _ => exact (hz rfl).elim
      | inl p =>
        have hw : p.2.1=flip w := by
          by_contra h
          exact hz (if_neg h)
        unfold U V
        rw [mask_some,mask_some]
        by_cases hd : p.1=d
        · rw [if_pos (show g (.inl p)=d from hd),if_pos (show wideGroup (fun _ : Unit => 0) (.inl p)=d from hd)]
          funext r
          cases r <;> simp [sharedY,values,row,tails,qY,hw,pAxis,cell]
        · rw [if_neg (show g (.inl p)≠d from hd),if_neg (show wideGroup (fun _ : Unit => 0) (.inl p)≠d from hd)]
  rw [he]

#print axioms transfer
end
end RectangularH3.OneSided.Twin.Mixed
