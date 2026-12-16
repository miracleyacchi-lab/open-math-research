import FoldChart34
import FoldTags34

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}
abbrev Hue := Bool × Bool

def Ready (S : T n g h f) (j : Double.Col n g h f) :=
  (∀ i w, cell (xA i) j w ∈ S) ∧ (∀ i w, cell (xB i) j w ∈ S)

def Reserved (S : T n g h f) (j : Double.Col n g h f) (i : A n) (k : B n) :=
  (∀ l, l≠i → ∀ w, cell (xA l) j w ∈ S) ∧
  (∀ l, l≠k → ∀ w, cell (xB l) j w ∈ S)

def aMark (a : Bool ↪ A n) : Bool ↪ Fin (count n g h) :=
  ⟨fun b => code (α (a b)),fun i j e => by
    by_contra h;exact code_inj.ne (neA (a.injective.ne h)) e⟩
def bMark (b : Bool ↪ B n) : Hue ↪ Fin (count n g h) :=
  ⟨fun t => code (β (b t.1) t.2),fun ⟨i,x⟩ ⟨j,y⟩ e => by
    by_contra h
    exact code_inj.ne (neB (fun z : (b i,x)=(b j,y) => h (Prod.ext (b.injective (congrArg Prod.fst z))
      (congrArg (Prod.snd (α:=B n) (β:=Bool)) z)))) e⟩

def frame (a : Bool ↪ A n) (b : Bool ↪ B n) : R n g h → ℂ :=
  two (xA (a false)) (xA (a true)) + two (xB (b false)) (xB (b true))

theorem shadow {S : T n g h f} {j : Double.Col n g h f}
    (a : Bool ↪ A n) (b : Bool ↪ B n) (p : Hue)
    (H : Reserved S j (a p.1) (b p.2)) (w : Fin 4 → ℂ) :
    ten (frame a b) (e j) w ∈ S ↔ cell (xA (a p.1)) j w + cell (xB (b p.2)) j w ∈ S := by
  have ha := H.1 (a (!p.1)) (a.injective.ne (by cases p.1 <;> decide)) w
  have hb := H.2 (b (!p.2)) (b.injective.ne (by cases p.2 <;> decide)) w
  have E : ten (frame (g:=g) (h:=h) a b) (e j) w =
      cell (xA (a p.1)) j w + cell (xB (b p.2)) j w +
        (cell (xA (a (!p.1))) j w + cell (xB (b (!p.2))) j w) := by
    rcases p with ⟨(_|_),(_|_)⟩ <;> funext i <;>
      simp only [frame,two,cell,ten,Pi.add_apply,Bool.not_true,Bool.not_false] <;> ring
  rw [E]
  exact S.add_mem_iff_left (S.add_mem ha hb)

def Hint (S : T n g h f) (a : Bool ↪ A n) (b : Bool ↪ B n) (p : Hue) (j : Double.Col n g h f) :=
    ten (frame a b) (e j) (mark (aMark (g:=g) (h:=h) a p.1)) ∈ S ∧
    (∀ u, ten (frame a b) (e j) (mark (bMark (g:=g) (h:=h) b (p.2,u))) ∈ S) ∧
    ((∀ w, ten (frame a b) (e j) w ∈ S) → Ready S j)

theorem link (a : Bool ↪ A n) (b : Bool ↪ B n) (p : Hue) (j : Double.Col n g h f) :
    Pack 1 (fun S : T n g h f => Active S → Reserved S j (a p.1) (b p.2) → Hint S a b p j) := by
  let i := a p.1
  let k := b p.2
  refine Pack.one (e (xA i)-e (xB k)) (e j) ?_
  intro S prod H P
  have M := shadow a b p P
  have step (w) : cell (xA i) j w - cell (xB k) j w ∈ S := by
    convert prod w using 1
    funext v
    simp only [cell,ten,Pi.sub_apply]
    ring
  refine ⟨(M _).mpr ?_,fun u => (M _).mpr ?_,?_⟩
  · have A := H.a i j
    apply S.add_mem A
    have X := S.sub_mem A (step (dir (α (g:=g) (h:=h) i)))
    rw [sub_sub_cancel] at X
    exact X
  · have B := H.b k u j
    apply (fun q => S.add_mem q B)
    have X := S.add_mem (step (dir (β (g:=g) (h:=h) k u))) B
    rw [sub_add_cancel] at X
    exact X
  intro V
  have HA (w) : cell (xA i) j w ∈ S := by
    convert S.smul_mem (2:ℂ)⁻¹ (S.add_mem ((M w).mp (V w)) (step w)) using 1
    funext v
    simp only [i,k,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro l
    by_cases h : l=i
    · rw [h];exact HA
    exact P.1 l h
  intro l
  by_cases h : l=k
  · rw [h]
    exact fun w => (S.add_mem_iff_right (HA w)).mp ((M w).mp (V w))
  exact P.2 l h

#print axioms shadow
#print axioms link
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
