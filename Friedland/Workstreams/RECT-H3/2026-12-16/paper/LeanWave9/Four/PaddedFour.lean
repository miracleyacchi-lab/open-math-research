import FourEven

/-! One additional middle coordinate of an ordinary color preserves
the entire marked direct sum. The three new actual radial labels force
all entries at the new coordinate once the old form is zero. -/
namespace RectangularH3.Four
open Model Nodal
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B]
variable (M : Model B 0) (hnz : ∀ j, M.v j ≠ 0)

def padModel : Model (B ⊕ Unit) 0 where
  grp := Sum.elim M.grp (fun _ => 0)
  rep := fun c => .inl (M.rep c)
  hrep := M.hrep
  w := M.w
  v := Sum.elim M.v (fun _ => 0)
  hvinj := by
    rintro (i|⟨⟩) (j|⟨⟩) h
    · exact congrArg Sum.inl (M.hvinj h)
    · exact (hnz i h).elim
    · exact (hnz j h.symm).elim
    · rfl
  theta := Sum.elim M.theta (fun _ => 0)
  htheta := M.htheta
  support := Fin.elim0
  omega := Fin.elim0
  hsum := fun l => l.elim0
  hω := fun l => l.elim0

def paddedLabel : M.Labels → (padModel M hnz).Labels
  | .inl j => .inl (.inl j)
  | .inr (.inl j) => .inr (.inl ⟨.inl j.val,fun he => j.property (Sum.inl.inj he)⟩)
  | .inr (.inr (.inl j)) => .inr (.inr (.inl ⟨.inl j.val,fun he => j.property (Sum.inl.inj he)⟩))
  | .inr (.inr (.inr (.inl u))) => .inr (.inr (.inr (.inl u)))
  | .inr (.inr (.inr (.inr (l,_)))) => l.elim0

theorem padded_X (q : M.Labels) (i : Ax 0) :
    (padModel M hnz).X (paddedLabel M hnz q) i = M.X q i := by
  rcases q with q|q|q|q|⟨l,q⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact l.elim0

theorem padded_Y_left (q : M.Labels) (j : B) :
    (padModel M hnz).Y (paddedLabel M hnz q) (.inl j) = M.Y q j := by
  rcases q with q|q|q|q|⟨l,q⟩
  · simp [paddedLabel,Y,unit]
  · simp [paddedLabel,padModel,Y,unit,Model.g]
  · simp [paddedLabel,padModel,Y,unit]
  · simp [paddedLabel,padModel,Y,unit,Model.g,Model.h]
  · exact l.elim0

theorem padded_Y_new (q : M.Labels) (u : Unit) :
    (padModel M hnz).Y (paddedLabel M hnz q) (.inr u) = 0 := by
  cases u
  rcases q with q|q|q|q|⟨l,q⟩
  · simp [paddedLabel,Y,unit]
  · simp [paddedLabel,padModel,Y,unit,Model.g]
  · simp [paddedLabel,padModel,Y,unit]
  · simp [paddedLabel,padModel,Y,unit,Model.g,Model.h]
  · exact l.elim0

theorem unpad_ann (j : B) (F : Bilin (B ⊕ Unit) 0)
    (h : (padModel M hnz).MarkAnn (.inl j) F) :
    M.MarkAnn j (fun k i => F (.inl k) i) := by
  obtain ⟨hr,ha,hb⟩ := h
  constructor
  · intro q
    have he := hr (paddedLabel M hnz q)
    simpa only [Fintype.sum_sum_type,padded_X,padded_Y_left,padded_Y_new,zero_mul,
      Finset.sum_const_zero,add_zero] using he
  · constructor
    · intro i
      have he := ha i
      change (∑ k, (padModel M hnz).Y (paddedLabel M hnz (.inl j)) k * F k i) = 0 at he
      simpa only [Fintype.sum_sum_type,padded_Y_left,padded_Y_new,zero_mul,
        Finset.sum_const_zero,add_zero] using he
    · intro k
      have he := hb (.inl k)
      change (∑ i, (padModel M hnz).X (paddedLabel M hnz (.inl j)) i * F (.inl k) i) = 0 at he
      simpa only [padded_X] using he

theorem padded_normal_zero (j : B) (F : Bilin (B ⊕ Unit) 0)
    (h : (padModel M hnz).MarkAnn (.inl j) F) (hOld : ∀ k : B, ∀ i, F (.inl k) i = 0) :
    F = 0 := by
  have hR (q : B ⊕ Unit) : R F q = 0 := by
    rcases q with k|⟨⟩
    · exact hOld k (Γ 0)
    · exact (radial_R h (.inr ())).trans (hOld M.g (Γ 0))
  have hQ (q : B ⊕ Unit) : Q F q = 0 := by
    rcases q with k|⟨⟩
    · exact hOld k (Γ 2)
    · rw [marked_Q h _ (by simp),hR,mul_zero]
  exact ext_zero h hR hQ

theorem padded_direct {T : Type*} [Fintype T] {s : T → B}
    (hD : Direct (fun t => Sum.inl (s t)) M.X M.Y) :
    Direct (fun t => Sum.inl (Sum.inl (s t))) (padModel M hnz).X (padModel M hnz).Y := by
  intro F hF hsum t
  have hh := hD (fun q j i => F q (.inl j) i)
    (fun q => unpad_ann M hnz (s q) (F q) (hF q))
    (fun j i => hsum (.inl j) i) t
  exact padded_normal_zero M hnz _ _ (hF t) (fun j i => congrFun (congrFun hh j) i)

#print axioms padded_direct
end
end RectangularH3.Four
