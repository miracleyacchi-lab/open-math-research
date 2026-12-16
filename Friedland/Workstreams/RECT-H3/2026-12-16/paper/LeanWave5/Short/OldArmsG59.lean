import NewArmsG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
theorem Q_rows_mem (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (f : Small a b c) (h : ∀ i, support i (f i) ∈ qSpace e p) : f ∈ qSpace e p := by
  have H := (qSpace e p).sum_mem (t := Finset.univ) (fun i _ => h i)
  convert H using 1
  funext i q
  simp only [support,Finset.sum_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Ne.symm hj]

theorem old_frame {n d : ℕ} (i : Fin n) (q : Bool → ℂ) :
    frame i (Sum.elim (fun _ : Fin d => 0) q) =
      Sum.elim (fun _ : Fin d => 0) (fun f => if f then transverse i q else q false) := by
  funext l
  cases l <;> rfl

theorem edge_select (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (i : Fin a) (s : Inc r e i) :
    ∃ q : Bool → ℂ, ∀ k : Fin a, xG e (.inl s.val.1) k * transverse k q = if k=i then 1 else 0 := by
  classical
  let t := s.val.1
  have hh (k : Fin a) : k = i ↔ k = e t s.val.2 := by rw [s.property]
  obtain ⟨q,h0,h1⟩ := edge_arm _ _ (h t)
    (if e t false=i then 1 else 0) (if e t true=i then 1 else 0)
  refine ⟨q,?_⟩
  intro k
  by_cases hk : e t false=k
  · have h' : e t true ≠ k := fun h' => h t (hk.trans h'.symm)
    simp [xG,t,← hk,(h s.val.1).symm,h0]
  · by_cases h' : e t true=k
    · simp [xG,t,← h',h s.val.1,h1]
    · have h'' : k ≠ i := by
        intro he
        have he := (hh k).mp he
        cases hb : s.val.2
        · exact hk (by simpa only [hb] using he.symm)
        · exact h' (by simpa only [hb] using he.symm)
      simp [xG,t,hk,h',h'']

theorem oldYQ (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (p : Par a b c r → ℂ) (i : Fin a) (s : Inc r e i) :
    support i (strip (yOld p s.val.1) 0) ∈ qSpace e p := by
  obtain ⟨q,hq⟩ := edge_select e h i s
  let t := s.val.1
  let A := quotientRows (rightColumn e p (.inl t) (Sum.elim (fun _ => 0) q))
  let B : Small a b c := fun k =>
    ownStrip (fun j => xG e (.inl t) k * (yOld p t j * q false)) 0
  have hA : A ∈ qSpace e p := right_memQ e p (.inl t) _
  have hB : B ∈ qSpace e p := Q_rows_mem e p B (fun k => ownQ e p k _ _)
  convert (qSpace e p).sub_mem hA hB using 1
  funext k l
  have H : A k =
      xG e (.inl t) k • (ownStrip (fun j => yOld p t j * q false) 0 +
        strip (fun j => yOld p t j * transverse k q) 0) := by
    change rowFrame k (fun j l => xG e (.inl t) k * (yG p (.inl t) j *
      Sum.elim (fun _ => 0) q l)) = _
    rw [frame_outer]
    simp only [yG,frame_old,old_frame,local_old_C,Bool.false_eq_true,↓reduceIte]
  change support i _ k l = (A k - B k) l
  rw [H]
  have hh := hq k
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])
  · cases f
    · (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])
    · simp only [strip,ownStrip,B,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
        ↓reduceIte,Bool.not_true, Bool.false_eq_true,zero_add,sub_zero]
      rw [mul_left_comm,hh]
      by_cases hk : k=i <;> simp [support,hk,strip,t]
  · cases f <;> (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])

theorem oldZQ (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (p : Par a b c r → ℂ) (i : Fin a) (s : Inc r e i) :
    support i (strip 0 (zOld p s.val.1)) ∈ qSpace e p := by
  obtain ⟨q,hq⟩ := edge_select e h i s
  let t := s.val.1
  let A := quotientRows (leftColumn e p (.inl t) (Sum.elim (fun _ => 0) q))
  let B : Small a b c := fun k =>
    ownStrip 0 (fun j => xG e (.inl t) k * (q false * zOld p t j))
  have hA : A ∈ qSpace e p := left_memQ e p (.inl t) _
  have hB : B ∈ qSpace e p := Q_rows_mem e p B (fun k => ownQ e p k _ _)
  convert (qSpace e p).sub_mem hA hB using 1
  funext k l
  have H : A k =
      xG e (.inl t) k • (ownStrip 0 (fun j => q false * zOld p t j) +
        strip 0 (fun j => transverse k q * zOld p t j)) := by
    change rowFrame k (fun j l => xG e (.inl t) k * (Sum.elim (fun _ => 0) q j *
      zG p (.inl t) l)) = _
    rw [frame_outer]
    simp only [zG,frame_old,old_frame,local_old_B,Bool.false_eq_true,↓reduceIte]
  change support i _ k l = (A k - B k) l
  rw [H]
  have hh := hq k
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])
  · cases f <;> (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])
  · cases f
    · (by_cases hk : k=i <;> simp [support,hk,strip,ownStrip,B])
    · simp only [strip,ownStrip,B,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
        ↓reduceIte,Bool.not_true,Bool.false_eq_true,zero_add,sub_zero]
      rw [← mul_assoc,hh]
      by_cases hk : k=i <;> simp [support,hk,strip,t]
#print axioms oldYQ
#print axioms oldZQ
end
end RectangularH3.G59
