import FixedEtaG59
namespace RectangularH3.G59
noncomputable section
variable {a b c r : ℕ}

theorem edge_q_unique (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (i : Fin a) (s : Inc r e i) (q q' : Bool → ℂ)
    (hq : ∀ k : Fin a, xG e (.inl s.val.1) k * transverse k q = if k=i then 1 else 0)
    (hq' : ∀ k : Fin a, xG e (.inl s.val.1) k * transverse k q' = if k=i then 1 else 0) :
    q=q' := by
  apply transverse_unique i (e s.val.1 (!s.val.2))
  · have hi := s.property
    cases H : s.val.2
    · simp only [H,Bool.not_false] at hi ⊢
      exact fun hj => h s.val.1 (hi.trans hj.symm)
    · simp only [H,Bool.not_true] at hi ⊢
      exact fun hj => h s.val.1 (hj.trans hi.symm)
  · have hh := hq i
    have hh' := hq' i
    have hi := s.property
    cases H : s.val.2
    · simp only [H] at hi
      have hn : e s.val.1 true ≠ i := fun hj => h s.val.1 (hi.trans hj.symm)
      simpa [xG,hi,hn] using hh.trans hh'.symm
    · simp only [H] at hi
      have hn : e s.val.1 false ≠ i := fun hj => h s.val.1 (hj.trans hi.symm)
      simpa [xG,hi,hn] using hh.trans hh'.symm
  · have hh := hq (e s.val.1 (!s.val.2))
    have hh' := hq' (e s.val.1 (!s.val.2))
    cases H : s.val.2
    · simpa [xG,H,h s.val.1] using hh.trans hh'.symm
    · simpa [xG,H,(h s.val.1).symm] using hh.trans hh'.symm

def chosenQ (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (i : Fin a) (s : Inc r e i) : Bool → ℂ :=
  (edge_select e h i s).choose

theorem chosenQ_correct (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (i : Fin a) (s : Inc r e i) (k : Fin a) :
    xG e (.inl s.val.1) k * transverse k (chosenQ e h i s) = if k=i then 1 else 0 :=
  (edge_select e h i s).choose_spec k

def penY (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    Small a b c := fun k =>
  if R s.val.1=some k then strip (fun j => transverse k (chosenQ e h i s)*yOld p s.val.1 j) 0 else 0
def penZ (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    Small a b c := fun k =>
  if R s.val.1=some k then strip 0 (fun j => transverse k (chosenQ e h i s)*zOld p s.val.1 j) else 0

theorem chosenY_mem (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    support i (strip (yOld p s.val.1) 0) + η • penY e R p h i s ∈ qEta e R η p := by
  obtain ⟨q,hq,hm⟩ := oldY_eta_basis e R η p h i s
  have he : q = chosenQ e h i s := edge_q_unique e h i s _ _ hq (chosenQ_correct e h i s)
  rwa [he] at hm

theorem chosenZ_mem (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    support i (strip 0 (zOld p s.val.1)) + η • penZ e R p h i s ∈ qEta e R η p := by
  obtain ⟨q,hq,hm⟩ := oldZ_eta_basis e R η p h i s
  have he : q = chosenQ e h i s := edge_q_unique e h i s _ _ hq (chosenQ_correct e h i s)
  rwa [he] at hm

#print axioms chosenY_mem
#print axioms chosenZ_mem
end
end RectangularH3.G59
