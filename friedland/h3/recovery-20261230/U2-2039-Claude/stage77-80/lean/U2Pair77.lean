import DuetU2.JBound
import DuetU2.Fam85P
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

structure Pack77 (P d K l : ℕ) (R : Type) where
  s : Fin P → R
  v : Fin P → R
  Y : Fin P → Fin K → R
  z : Fin P → Fin l → R
  W : Fin d → Fin P → R

namespace Pack77
variable {R T : Type}

def map (F : R → T) (A : Pack77 P d K l R) : Pack77 P d K l T :=
  ⟨F ∘ A.s,F ∘ A.v,fun i=>F ∘ A.Y i,fun i=>F ∘ A.z i,fun i=>F ∘ A.W i⟩

def cut (hx : x ≤ K) (hm : m ≤ l) (A : Pack77 P d K l R) : Pack77 P d x m R :=
  ⟨A.s,A.v,fun i=>A.Y i ∘ Fin.castLE hx,fun i=>A.z i ∘ Fin.castLE hm,A.W⟩

def pad (K l : ℕ) (A : Pack77 P d x m ℂ) : Pack77 P d K l ℂ :=
  ⟨A.s,A.v,fun i j=>if h:j.val<x then A.Y i ⟨_,h⟩ else 0,
    fun i j=>if h:j.val<m then A.z i ⟨_,h⟩ else 0,A.W⟩

theorem cut_pad (hx:x≤K) (hm:m≤l) (A: Pack77 P d x m ℂ) :
    (A.pad K l).cut hx hm=A := by
  cases A
  simp [cut,pad,Function.comp_def]

abbrev Keys (P d K l : ℕ) :=
  Fin P ⊕ Fin P ⊕ Fin P × Fin K ⊕ Fin P × Fin l ⊕ Fin d × Fin P

def code (A: Pack77 P d K l R) : Keys P d K l → R :=
  Sum.elim A.s (Sum.elim A.v (Sum.elim (Function.uncurry A.Y)
    (Sum.elim (Function.uncurry A.z) (Function.uncurry A.W))))

def build (F: Keys P d K l → R) : Pack77 P d K l R :=
  ⟨fun i=>F (.inl i),fun i=>F (.inr (.inl i)),
   fun i j=>F (.inr (.inr (.inl (i,j)))), fun i j=>F (.inr (.inr (.inr (.inl (i,j))))),
   fun i j=>F (.inr (.inr (.inr (.inr (i,j)))))⟩

def templ (ι: Keys P d K l → σ) : Pack77 P d K l (MvPolynomial σ ℂ) :=
  build (fun i=>MvPolynomial.X (ι i))

theorem specialize (ι: Keys P d K l → σ) (f:σ→ℂ) :
    (templ ι).map (MvPolynomial.eval f) = build (f ∘ ι) := by
  simp [map,templ,build,Function.comp_def]

abbrev Col (P d : ℕ) := Fin P ⊕ Fin P × Fin d

def cols (A: Pack77 P d K l ℂ) := famCols (le_refl P) A.s A.v A.Y A.z A.W
def group (A: Pack77 P d K l ℂ) (c:Fin P→ℂ) :=
  family69 (le_refl P) A.s A.v c A.Y A.z (span ℂ (Set.range A.W))
def poly (A: Pack77 P d K l (MvPolynomial σ ℂ)) :=
  famColsP (le_refl P) A.s A.v A.Y A.z A.W

def joint (A: Pack77 P d K l (MvPolynomial σ ℂ)) (B: Pack77 Q e K l (MvPolynomial σ ℂ)) :
    Matrix (Fin K × Fin l) (Col P d ⊕ Col Q e) (MvPolynomial σ ℂ) :=
  Matrix.of fun ab i=>Sum.elim A.poly B.poly i ab

theorem scaled {ι V:Type} [AddCommGroup V] [Module ℂ V] (v:ι→V) (c:ι→ℂ)
    (hc:∀i,c i≠0) :
    span ℂ (Set.range fun i=>c i • v i) = span ℂ (Set.range v) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact smul_mem _ _ (subset_span ⟨i,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h:c i • v i ∈ span ℂ (Set.range fun i=>c i • v i):=subset_span ⟨i,rfl⟩
  have t:=smul_mem _ (c i)⁻¹ h
  rw [inv_smul_smul₀ (hc i)] at t
  exact t

theorem pair_span (A: Pack77 P d K l ℂ) (B:Pack77 Q e K l ℂ) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    span ℂ (Set.range (Sum.elim A.cols B.cols))=span ℂ (A.group c ∪ B.group c'):=by
  have u : Set.range (Sum.elim A.cols B.cols) = Set.range A.cols ∪ Set.range B.cols := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i=> exact .inl ⟨i,rfl⟩
      | inr i=> exact .inr ⟨i,rfl⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr i,rfl⟩
  rw [u,span_union,span_union]
  exact congrArg₂ (· ⊔ ·) (span_famCols _ _ _ c _ _ _) (span_famCols _ _ _ c' _ _ _)

theorem rank_eval (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (u:σ→ℂ) (ha:Function.Injective (A.map (MvPolynomial.eval u)).s)
    (hb:Function.Injective (B.map (MvPolynomial.eval u)).s) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    ((joint A B).map (MvPolynomial.eval u)).rank =
      finrank ℂ (span ℂ ((A.map (MvPolynomial.eval u)).group c ∪ (B.map (MvPolynomial.eval u)).group c')):=by
  let a:=A.map (MvPolynomial.eval u)
  let b:=B.map (MvPolynomial.eval u)
  let v:=Sum.elim a.cols b.cols
  let f : Col P d ⊕ Col Q e → ℂ := Sum.elim (colScale a.s) (colScale b.s)
  have nz:∀i,f i≠0:=by
    rintro (i|i)
    · exact colScale_ne_zero a.s ha i
    exact colScale_ne_zero b.s hb i
  have eq : (joint A B).map (MvPolynomial.eval u) =
      Matrix.of (fun (ab:Fin K × Fin l) i=>(f i • v i) ab.1 ab.2) := by
    ext ab i
    cases i with
    | inl i=>exact eval_famColsP _ A.s A.v A.Y A.z A.W u ha i ab
    | inr i=>exact eval_famColsP _ B.s B.v B.Y B.z B.W u hb i ab
  rw [eq,rank_of_cols,scaled v f nz,pair_span a b c c']

#print axioms rank_eval
end Pack77
end
end RectangularH3.U2Jan
