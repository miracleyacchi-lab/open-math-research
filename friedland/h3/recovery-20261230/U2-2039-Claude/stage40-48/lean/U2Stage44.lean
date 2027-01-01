import U2Stage43
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {K R B O :Type} {a b t r m:ℕ}

def mark44 (lab:Labels40 m t r) (mark:K↪Fin m) : K↪Fin r:=
  ⟨fun i=>lab (.inl (mark i)),fun _ _ h=>mark.injective (Sum.inl.inj (lab.injective h))⟩

def append44 (lab:Labels40 m t r) (mark:K↪Fin m) (u:Fin t↪R) (i k:K)
    (dx:R→Fin a→ℂ) (v:HighS2135 a b m O→ℂ) : HighS2135 a b r O→ℂ:=
  Sum.elim (Sum.elim
    (fun z=>Sum.elim (fun p=>paperRawX1716 v p z.2) (fun s=>dx (u s) z.2) (lab.symm z.1))
    (fun z=>Sum.elim (fun p=>paperRawY1716 v p z.2)
      (fun _=>paperRawY1716 v (mark i) z.2-paperRawY1716 v (mark k) z.2) (lab.symm z.1)))
    (fun _=>0)

abbrev radial44 (v:HighS2135 a b r O→ℂ) :=
  highRadial2135 (paperRawX1716 v) (paperRawY1716 v)
abbrev alias44 (mark:K↪Fin r) (dy:K→B→Fin b→ℂ) (dx:R→Fin a→ℂ)
    (v:HighS2135 a b r O→ℂ) : Matrix (Rows34 K R B) (Fin a×Fin b) ℂ:=
  (high_real_alias_poly2227 mark dy dx).map (eval v)

theorem entry44 (mark:K↪Fin r) (dy:K→B→Fin b→ℂ) (dx:R→Fin a→ℂ)
    (v:HighS2135 a b r O→ℂ) (z:Rows34 K R B) (w:Fin a×Fin b) :
    alias44 mark dy dx v z w=Sum.elim
      (fun ib:K×B=>paperRawX1716 v (mark ib.1) w.1 * dy ib.1 ib.2 w.2)
      (Sum.elim (fun ri:R×K=>dx ri.1 w.1 * paperRawY1716 v (mark ri.2) w.2)
        (fun ij:off33 K=>paperRawX1716 v (mark ij.val.1) w.1 * paperRawY1716 v (mark ij.val.2) w.2)) z:=by
  have first (g:HighS2135 a b r O) (c:ℂ):eval v (X g * C c)=v g*c:=
    (map_mul (eval v) (X g) (C c)).trans (congrArg₂ (· * ·) (eval_X g) (eval_C c))
  have second (g:HighS2135 a b r O) (c:ℂ):eval v (C c * X g)=c*v g:=
    (map_mul (eval v) (C c) (X g)).trans (congrArg₂ (· * ·) (eval_C c) (eval_X g))
  have third (g z:HighS2135 a b r O):eval v (X g * X z)=v g*v z:=
    (map_mul (eval v) (X g) (X z)).trans (congrArg₂ (· * ·) (eval_X g) (eval_X z))
  rcases z with ib|ri|ij
  · exact first (.inl (.inl (mark ib.1,w.1))) (dy ib.1 ib.2 w.2)
  · exact second (.inl (.inr (mark ri.2,w.2))) (dx ri.1 w.1)
  exact third (.inl (.inl (mark ij.val.1,w.1))) (.inl (.inr (mark ij.val.2,w.2)))

/-- Append actual rank-one products. At a new label s the product is
    dx(u s) tensor (Y(mark i) minus Y(mark k)). -/
theorem appendRows44 (lab:Labels40 m t r) (mark:K↪Fin m) (u:Fin t↪R) (i k:K)
    (dy:K→B→Fin b→ℂ) (dx:R→Fin a→ℂ) (v:HighS2135 a b m O→ℂ) :
    let v':=append44 lab mark u i k dx v
    let A:=alias44 mark dy dx v
    alias44 (mark44 lab mark) dy dx v'=A ∧
    (∀p,radial44 v' (lab (.inl p))=radial44 v p) ∧
    (∀s,radial44 v' (lab (.inr s))=A (slots42 i u s)-A (slots42 k u s)):=by
  dsimp only
  constructor
  · ext z w
    rw [entry44,entry44]
    have read (h:K):mark44 lab mark h=lab (.inl (mark h)):=rfl
    rcases z with z|z|z <;>
      simp [read,append44,paperRawX1716,paperRawY1716]
  constructor
  · intro p
    funext z
    simp [radial44,highRadial2135,append44,paperRawX1716,paperRawY1716]
  intro s
  funext z
  rw [Pi.sub_apply,entry44,entry44]
  simp [radial44,highRadial2135,append44,paperRawX1716,paperRawY1716,slots42,own34,mul_sub]

theorem restrict44 (lab:Labels40 m t r) (mark:K↪Fin m) (u:Fin t↪R) (i k:K)
    (dy:K→B→Fin b→ℂ) (dx:R→Fin a→ℂ) (v:HighS2135 a b m O→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-m)) ℂ)
    (ker:LinearMap.range N.mulVecLin=LinearMap.ker (radial44 v).mulVecLin) :
    let v':=append44 lab mark u i k dx v
    let A:=alias44 mark dy dx v
    ∀x,radial44 v' *ᵥ x=0 ↔ (∃y,N *ᵥ y=x) ∧
      ∀s,(A *ᵥ x) (slots42 i u s)=(A *ᵥ x) (slots42 k u s):=by
  intro v' A x
  obtain ⟨_,base,step⟩:=appendRows44 lab mark u i k dy dx v
  have one (p:Fin m):(radial44 v' *ᵥ x) (lab (.inl p))=(radial44 v *ᵥ x) p:=
    congrArg (fun row=>row ⬝ᵥ x) (base p)
  have two (s:Fin t):(radial44 v' *ᵥ x) (lab (.inr s))=0 ↔
      (A *ᵥ x) (slots42 i u s)=(A *ᵥ x) (slots42 k u s):=by
    change radial44 v' (lab (.inr s)) ⬝ᵥ x=0 ↔ _
    rw [show radial44 v' (lab (.inr s))=A (slots42 i u s)-A (slots42 k u s) from step s,
      sub_dotProduct,sub_eq_zero]
    rfl
  have old:(∃y,N *ᵥ y=x) ↔ radial44 v *ᵥ x=0:=by
    change x∈LinearMap.range N.mulVecLin ↔ x∈LinearMap.ker (radial44 v).mulVecLin
    rw [ker]
  rw [old]
  constructor
  · intro hx
    exact ⟨funext fun p=>(one p).symm.trans (congrFun hx _),fun s=>(two s).mp (congrFun hx _)⟩
  rintro ⟨p,q⟩
  funext z
  obtain ⟨s,rfl⟩:=lab.surjective z
  cases s with
  | inl j=>exact (one j).trans (congrFun p j)
  | inr j=>exact (two j).mpr (q j)
#print axioms appendRows44
#print axioms restrict44
end
end RectangularH3.U2Jan
