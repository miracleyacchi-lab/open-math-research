import U2Sweep95
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
variable {I J G:Type}

section
variable [DecidableEq I] [DecidableEq G] [Fintype J]

def group96 (P d Q e K m s z:ℕ) (label:J→G) (free:G→Finset I):Prop:=
  ∀T:Finset G,H91 P d Q e (K-(T.biUnion free).card) (m+2) s z ≤
    Fintype.card J-(Finset.univ.filter (fun j=>label j∈T)).card

theorem grouped96 (label:J→G) (free:G→Finset I)
    (cond:group96 P d Q e K m s z label free):
    Cond95 P d Q e K m s z (fun j=>free (label j)):=by
  intro T
  have hu:used95 (fun j=>free (label j)) T=(T.image label).biUnion free:=by
    ext i
    simp [used95]
  have hs:T⊆Finset.univ.filter (fun j=>label j∈T.image label):=by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem label hj⟩
  rw [hu]
  exact (cond _).trans (Nat.sub_le_sub_left (Finset.card_le_card hs) _)

end

def allowed96 (y:I→Fin K→ℂ) (A:Finset I):=span ℂ (y '' (A:Set I))
def pool96 (l:ℕ) (W:Submodule ℂ (Fin K→ℂ)):Set (Tx82 K l):=
  {t|∃y∈W,∃v:Fin l→ℂ,t=tensor y v}

section
variable [Fintype J] [DecidableEq I]
theorem select96 {S:Submodule ℂ (Tx82 K (m+2))} {y:I→Fin K→ℂ}
    (h:Sweep95 P d Q e K m s z S y)
    (slots:J→Finset I) (cond:Cond95 P d Q e K m s z slots):
    ∃(Y:J→Fin K→ℂ) (Z:J→Fin (m+2)→ℂ),(∀j,Y j∈allowed96 y (slots j)) ∧
      S ⊔ span ℂ (Set.range (fun j=>tensor (Y j) (Z j)))=⊤:=by
  let D:=fun j=>pool96 (m+2) (allowed96 y (slots j))
  have nz:∀j,(D j).Nonempty:=fun _=>⟨_,0,Submodule.zero_mem _,0,rfl⟩
  have free:∀j,∀i∈slots j,∀k:Fin (m+2),tensor (y i) (unit94 k)∈span ℂ (D j):=by
    intro j i hi k
    exact subset_span ⟨y i,subset_span ⟨i,hi,rfl⟩,_,rfl⟩
  obtain ⟨f,hf,hc⟩:=fill95 h slots cond D nz free
  change ∀j,∃u∈allowed96 y (slots j),∃v:Fin (m+2)→ℂ,f j=tensor u v at hf
  choose Y hY Z hZ using hf
  exact ⟨Y,Z,hY,by rw [←show f=(fun j=>tensor (Y j) (Z j)) from funext hZ];exact hc⟩

theorem eq84_96 [Fintype I] (hp:d+1≤P) (hq:e+1≤Q) (slots:J→Finset I)
    (cond:Cond95 P d Q e K m s z slots):
    ∃(a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (extra:Extra91 s z→Fin K→ℂ)
      (y:I→Fin K→ℂ) (Y:J→Fin K→ℂ) (Z:J→Fin (m+2)→ℂ),a.Proper ∧ b.Proper ∧
      (∀j,Y j∈allowed96 y (slots j)) ∧
      added91 a b extra ⊔ span ℂ (Set.range (fun j=>tensor (Y j) (Z j)))=⊤:=by
  obtain ⟨a,b,w,ha,hb,_,pr⟩:=eq83_93 hp hq K m s z
  obtain ⟨u,hu⟩:=(sweep95 pr I).point
  obtain ⟨Y,Z,hy,top⟩:=select96 hu slots cond
  exact ⟨a,b,w,Function.curry u,Y,Z,ha,hb,hy,top⟩

end
#print axioms grouped96
#print axioms select96
#print axioms eq84_96
end
end RectangularH3.U2Jan
