import ShearExc33

/-! Reserve two old rows. The two signs of the difference product,
rather than a generic perturbation, make the final sum invertible. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def complement (i : Fin 3) : Bool ↪ Fin 3 where
  toFun b := if i=0 then (if b then 2 else 1) else
    (if b then (if i=1 then 2 else 1) else 0)
  inj' := by fin_cases i <;> rintro (_|_) (_|_) <;> decide

theorem omit_color (i : Fin 3) (b) : complement i b≠i := by
  fin_cases i <;> cases b <;> decide

theorem other_color {i k : Fin 3} (h : k≠i) : ∃ b, complement i b=k := by
  fin_cases i <;> fin_cases k <;> first | decide | exact (h rfl).elim

def sumThree (d : ℕ) (r : Fin 3 ↪ Fin s) : Row s d → ℂ :=
  e (.inl (r 0)) + e (.inl (r 1)) + e (.inl (r 2))

theorem sumThree_apply (d : ℕ) (r : Fin 3 ↪ Fin s) (i : Fin 3) :
    sumThree d r = e (.inl (r (complement i false))) + e (.inl (r (complement i true))) +
      e (.inl (r i)) := by
  fin_cases i <;> norm_num [sumThree,complement] <;> abel

def Last (S : Lab s d f) (j : Col s d f) (r : Fin 3 ↪ Fin s) (i : Fin 3) :=
  (∀ k, k≠i → ten (sumThree d r) (e j) (moment (r k)) ∈ S) ∧
  (ten (sumThree d r) (e j) (moment (r i)) ∈ S → Done S j)

theorem twin (a : Fin s) (r : Fin 3 ↪ Fin s) (i : Fin 3) (j : Col s d f) :
    Pack 1 (fun S : Lab s d f => Owned a S →
      Left S j ((complement i).trans r) → Last S j r i) := by
  let p := (complement i).trans r
  let u := p false
  let v := p true
  let X : Row s d → ℂ := e (.inl u)-e (.inl v)
  refine Pack.one X (e j) ?_
  intro S prod H L
  have dif (w) : cell (.inl u) j w - cell (.inl v) j w ∈ S := by
    convert prod w using 1
    funext q
    simp only [X,cell,ten,Pi.sub_apply]
    ring
  have known (w) : cell (.inl (r i)) j w ∈ S := by
    apply L.2
    rintro ⟨b,h⟩
    exact omit_color i b (r.injective h)
  have sum (w : Fin 3 → ℂ) :
      ten (sumThree d r) (e j) w = cell (.inl u) j w+cell (.inl v) j w+cell (.inl (r i)) j w := by
    rw [sumThree_apply d r i]
    funext q
    simp only [u,v,p,Function.Embedding.trans_apply,cell,ten,Pi.add_apply]
    ring
  have uv : cell (.inl u) j (moment v) ∈ S := by
    have h := S.add_mem (dif (moment v)) (H.oldRow v j)
    rw [sub_add_cancel] at h
    exact h
  have vu : cell (.inl v) j (moment u) ∈ S := by
    have h := S.sub_mem (H.oldRow u j) (dif (moment u))
    rw [sub_sub_cancel] at h
    exact h
  constructor
  · intro k e
    rw [sum]
    obtain ⟨b,rfl⟩ := other_color e
    cases b
    · exact S.add_mem (S.add_mem (H.oldRow u j) vu) (known _)
    · exact S.add_mem (S.add_mem uv (H.oldRow v j)) (known _)
  intro M
  rw [sum] at M
  have add := (S.add_mem_iff_left (known _)).mp M
  have two : (2:ℂ) • cell (.inl u) j (moment (r i)) ∈ S := by
    rw [two_smul]
    convert S.add_mem add (dif (moment (r i))) using 1
    abel
  have u0 := S.smul_mem (2:ℂ)⁻¹ two
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] at u0
  have all := three_cell S (.inl u) j (p.injective.ne Bool.false_ne_true)
    (r.injective.ne (omit_color i false)) (r.injective.ne (omit_color i true))
    (H.oldRow u j) uv u0
  apply L.done
  rintro (_|_) w
  · exact all w
  have A := S.sub_mem (all w) (dif w)
  rw [sub_sub_cancel] at A
  exact A

#print axioms twin
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
