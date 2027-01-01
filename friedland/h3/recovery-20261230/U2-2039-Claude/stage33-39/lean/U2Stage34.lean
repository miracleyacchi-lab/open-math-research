import U2Stage33
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
variable {K R B J : Type} {E : ℕ}
abbrev Rows34 (K R B:Type) := K×B ⊕ R×K ⊕ off33 K
abbrev Home34 (K R B J:Type) := Out33 K (B⊕R) J

abbrev Neighbors34 (K J:Type) := ∀ i:K, J ≃ {l:K // l≠i}
def out34 (p:Neighbors34 K J) (i:K) (t:J) : off33 K :=
  ⟨(i,(p i t).val),(p i t).property.symm⟩
def in34 (p:Neighbors34 K J) (i:K) (t:J) : off33 K :=
  ⟨((p i t).val,i),(p i t).property⟩
def left34 (p:Neighbors34 K J) (z:off33 K) : J :=
  (p z.val.1).symm ⟨z.val.2,z.property.symm⟩
def right34 (p:Neighbors34 K J) (z:off33 K) : J :=
  (p z.val.2).symm ⟨z.val.1,z.property⟩

def own34 (i:K) : B ⊕ R → Rows34 K R B
  | .inl t => .inl (i,t)
  | .inr t => .inr (.inl (t,i))
def share34 (z:off33 K):Rows34 K R B:=.inr (.inr z)

variable [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] [DecidableEq R] [DecidableEq B]

def combine34 (i:K) (f:B⊕R→ℂ) : Rows34 K R B → ℂ :=
  ∑s,Pi.single (own34 i s) (f s)

def mix34 (p:Neighbors34 K J) (f g:off33 K→B⊕R→ℂ) :
    Matrix (Home34 K R B J) (Rows34 K R B) ℂ :=
  Matrix.of fun row => match row with
  | .inl (i,.inl s) => Pi.single (own34 i s) 1
  | .inl (i,.inr (.inl t)) => Pi.single (share34 (out34 p i t)) 1 + combine34 i (f (out34 p i t))
  | .inl (i,.inr (.inr t)) => Pi.single (share34 (in34 p i t)) 1 - combine34 i (g (in34 p i t))
  | .inr e => e.elim

theorem blend34 (i:K) (f:B⊕R→ℂ) (v:Rows34 K R B→ℂ) :
    combine34 i f ⬝ᵥ v = ∑s, f s * v (own34 i s) := by
  unfold combine34
  rw [sum_dotProduct]
  simp only [single_dotProduct]

/-- One mix per marked point. A common row has two different readings.
    Corrections in one block use only the private rows of that block. -/
theorem action34 (p:Neighbors34 K J) (f g:off33 K→B⊕R→ℂ)
    (v:Rows34 K R B→ℂ) (i:K) :
    (∀ s,(mix34 p f g *ᵥ v) (.inl (i,.inl s))=v (own34 i s)) ∧
    (∀ t,(mix34 p f g *ᵥ v) (.inl (i,.inr (.inl t)))=
      v (share34 (out34 p i t))+∑s, f (out34 p i t) s*v (own34 i s)) ∧
    (∀ t,(mix34 p f g *ᵥ v) (.inl (i,.inr (.inr t)))=
      v (share34 (in34 p i t))-∑s, g (in34 p i t) s*v (own34 i s)) := by
  constructor
  · intro s
    change Pi.single (own34 i s) (1:ℂ) ⬝ᵥ v=_
    rw [single_dotProduct,one_mul]
  constructor
  · intro t
    change (Pi.single (share34 (out34 p i t)) (1:ℂ)+combine34 i (f (out34 p i t))) ⬝ᵥ v=_
    rw [add_dotProduct,single_dotProduct,one_mul,blend34]
  intro t
  change (Pi.single (share34 (in34 p i t)) (1:ℂ)-combine34 i (g (in34 p i t))) ⬝ᵥ v=_
  rw [sub_dotProduct,single_dotProduct,one_mul,blend34]

/-- Every independent target passing the simultaneous private pair test is
    attained by a single shared matrix, with fixed scalar row operations. -/
theorem realize34 (p:Neighbors34 K J) (x:Home34 K R B J×Fin E→ℂ) (cv:pairCover33 x) :
    ∃ (f g:off33 K→B⊕R→ℂ) (Y:Matrix (Rows34 K R B) (Fin E) ℂ),
      ∀ i t,(mix34 p f g * Y) i t=x (i,t) := by
  let A (i:K) (s:B⊕R) (t:Fin E) := x (.inl (i,.inl s),t)
  let U (z:off33 K) (t:Fin E) := x (.inl (z.val.1,.inr (.inl (left34 p z))),t)
  let V (z:off33 K) (t:Fin E) := x (.inl (z.val.2,.inr (.inr (right34 p z))),t)
  choose f g prof using fun z:off33 K=>cv z (fun t=>U z t-V z t)
  let W (z:off33 K) (t:Fin E):=U z t-∑s,f z s*A z.val.1 s t
  have readU (z:off33 K) (t:Fin E):W z t+(∑s,f z s*A z.val.1 s t)=U z t:=sub_add_cancel _ _
  have readV (z:off33 K) (t:Fin E):W z t-(∑s,g z s*A z.val.2 s t)=V z t:=by
    unfold W
    rw [sub_sub,show (∑s,f z s*A z.val.1 s t)+(∑s,g z s*A z.val.2 s t)=U z t-V z t from prof z t]
    abel
  let Y:Matrix (Rows34 K R B) (Fin E) ℂ:=Matrix.of fun z t=>match z with
    | .inl (i,u) => A i (.inl u) t
    | .inr (.inl (v,i)) => A i (.inr v) t
    | .inr (.inr z) => W z t
  have pr (i:K) (s:B⊕R) (t:Fin E):Y (own34 i s) t=A i s t:=by cases s <;> rfl
  refine ⟨f,g,Y,?_⟩
  rintro (⟨i,s⟩|e) t
  · let y:Rows34 K R B→ℂ:=fun z=>Y z t
    change (mix34 p f g *ᵥ y) (.inl (i,s))=_
    obtain ⟨b,u,v⟩:=action34 p f g y i
    rcases s with s|(s|s)
    · exact (b s).trans (pr i s t)
    · rw [u]
      simp only [y,pr]
      refine (readU (out34 p i s) t).trans ?_
      simp [U,out34,left34]
    rw [v]
    simp only [y,pr]
    refine (readV (in34 p i s) t).trans ?_
    simp [V,in34,right34]
  exact e.elim
#print axioms realize34
end
end RectangularH3.U2Jan
