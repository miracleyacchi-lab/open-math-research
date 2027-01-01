import U2Lines90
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

def cap91 (j k t s z:ℕ):ℕ:=
  min (j+s+z)
    (min (if 0<s+z then k+min s z else j+s+z)
         (if 0<s ∧ 0<z then t else j+s+z))

def gain91 (P d Q e K l s z:ℕ) :=
  max (J87 P d Q e K l)
    (cap91 (J87 P d Q e K l) (K+J87 P d Q e K (l-1)) (2*K+J87 P d Q e K (l-2)) s z)
def H91 (P d Q e K l s z:ℕ) :=K*l-gain91 P d Q e K l s z

theorem pay91 {j k t:ℕ} (s z:ℕ):
    cap91 j k t s z≤j+s+z ∧
    (0<s→cap91 j k t s z≤k+z) ∧
    (0<z→cap91 j k t s z≤k+s) ∧
    (0<s→0<z→cap91 j k t s z≤t):=by
  unfold cap91
  split_ifs <;> omega

abbrev Extra91 (s z:ℕ):=Fin s ⊕ Fin z
def dir91 (m:ℕ) : Extra91 s z→Fin (m+2):=Sum.elim (fun _=>low90 m) (fun _=>high90 m)
def newColumn91 (m:ℕ) (y:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):=
  lineMap90 K (dir91 m i) (y i)

def added91 (a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (y:Extra91 s z→Fin K→ℂ) :=
  combined a b ⊔ span ℂ (Set.range (newColumn91 m y))

theorem add91 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ) :
    ∃y:Extra91 s z→Fin K→ℂ, gain91 P d Q e K (m+2) s z≤finrank ℂ (added91 a b y):=by
  let J:=J87 P d Q e K
  let S:=combined a b
  let A:=line90 K (low90 m)
  let B:=line90 K (high90 m)
  obtain ⟨h0,h1,h2,h3⟩:=lines90 h hd he
  obtain ⟨q0,q1,q2,q3⟩:=pay91 (j:=J (m+2)) (k:=K+J (m+1)) (t:=2*K+J m) s z
  obtain ⟨f,fa,fb,fn⟩:=two88 S A B (q0.trans (Nat.add_le_add_right (Nat.add_le_add_right h0 s) z))
    (fun hs=>(q1 hs).trans (Nat.add_le_add_right h1 z))
    (fun hz=>(q2 hz).trans (Nat.add_le_add_right h2 s)) (fun hs hz=>(q3 hs hz).trans h3)
  have pick:∀i:Extra91 s z,∃y:Fin K→ℂ,lineMap90 K (dir91 m i) y=f i:=by
    rintro (i|j)
    · exact fa i
    exact fb j
  choose y hy using pick
  refine ⟨y,?_⟩
  have eq:newColumn91 m y=f:=funext hy
  unfold added91
  rw [eq]
  exact max_le (h0.trans (Submodule.finrank_mono le_sup_left)) fn

theorem deficit91 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ):
    ∃y:Extra91 s z→Fin K→ℂ, K*(m+2)-finrank ℂ (added91 a b y)≤H91 P d Q e K (m+2) s z:=by
  obtain ⟨y,hy⟩:=add91 h hd he s z
  exact ⟨y,Nat.sub_le_sub_left hy _⟩
#print axioms add91
#print axioms deficit91
end
end RectangularH3.U2Jan
