import PlusLiteral
import PlaneGap78
namespace RectangularH3.U2Jan.Box78
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 55000

def pack (a b r:ℕ):ℕ := (a*32768+b)*1048576+r
def Aof (w:ℕ) := w/34359738368
def Bof (w:ℕ) := w/1048576%32768
def Rof (w:ℕ) := w%1048576
def atPos (W i:ℕ) := (W >>> (41*i))%2199023255552

noncomputable def pass (w:ℕ):Bool :=
  let a:=Aof w
  let b:=Bof w
  let r:=Rof w
  decide (25≤a ∧ 4*a≤b) && Literal4125.window (a,b,r) && Literal4125.accepted (a,b,r)

noncomputable def scan (W high:ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,low =>
    let w:=atPos W n
    decide (low<w ∧ w≤high) && pass w && scan W high n w

def decode (W:ℕ) : ℕ → List ℕ
  | 0=>[]
  | n+1=>atPos W n :: decode W n

structure Good (xs:List ℕ) (lo hi n:ℕ) : Prop where
  len : xs.length=n
  nodup : xs.Nodup
  facts : ∀ w∈xs, lo<w ∧ w≤hi ∧ pass w=true

theorem verify {W n lo hi:ℕ} (h:scan W hi n lo=true) :
    Good (decode W n) lo hi n := by
  induction n generalizing lo with
  | zero=> simp [decode];exact ⟨rfl,List.nodup_nil,by simp⟩
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨a,b⟩,p⟩,v⟩:=h
    have next:=ih v
    rw [decode]
    refine ⟨by rw [List.length_cons,next.len],List.nodup_cons.mpr ⟨?_,next.nodup⟩,?_⟩
    · intro z
      exact lt_irrefl _ (next.facts _ z).1
    intro w hw
    rcases List.mem_cons.mp hw with rfl|l
    · exact ⟨a,b,p⟩
    exact ⟨lt_trans a (next.facts _ l).1,(next.facts _ l).2⟩

theorem merge {xs ys:List ℕ} {lo mid hi m n:ℕ}
    (h:Good xs lo mid m) (g:Good ys mid hi n) (l:lo≤mid) (r:mid≤hi) :
    Good (xs++ys) lo hi (m+n) := by
  refine ⟨by rw [List.length_append,h.len,g.len],?_,?_⟩
  · rw [List.nodup_append]
    refine ⟨h.nodup,g.nodup,?_⟩
    intro i s j t eq
    subst j
    exact not_lt_of_ge (h.facts i s).2.1 (g.facts i t).1
  intro w hw
  rcases List.mem_append.mp hw with s|t
  · obtain ⟨x,y,z⟩:=h.facts _ s
    exact ⟨x,y.trans r,z⟩
  obtain ⟨x,y,z⟩:=g.facts _ t
  exact ⟨lt_of_le_of_lt l x,y,z⟩

def Valid (w:ℕ):Prop :=
  let a:=Aof w
  let b:=Bof w
  let r:=Rof w
  let c:=smallRankHigh0225 a b r
  pack a b r=w ∧ 25≤a ∧ 4*a≤b ∧ literalFiniteWindow0031 a b r ∧ ¬Half a b r ∧
    expected a b c=r ∧ GridSpan a b c r ∧
    (PlusPlane.Two a b c r ∨ PlusPlane.Two b a c r)

theorem valid {w:ℕ} (p:pass w=true) : Valid w := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨x,y⟩,win⟩,yes⟩:=p
  let a:=Aof w
  let b:=Bof w
  let r:=Rof w
  unfold Literal4125.window at win
  dsimp only at win
  obtain ⟨hw,nd,nd'⟩:=of_decide_eq_true win
  have h: a+b-2≤smallRankHigh0225 a b r := by
    have t:=hw.2.2.2.2.2.2.1
    unfold L at t
    exact (Nat.le_add_right _ _).trans t
  refine ⟨?_,x,y,hw,fun e=>e.elim nd nd',HalfBox.top hw,PlusBoxes.yes hw yes,
    (PlusPlane.two_iff h (by unfold a;omega) (by unfold b;omega) (HalfBox.top hw) ⟨nd,nd'⟩).mp yes⟩
  unfold pack Aof Bof Rof
  omega

theorem certified {xs:List ℕ} {lo hi n:ℕ} (h:Good xs lo hi n) :
    xs.toFinset.card=n ∧ ∀ w∈xs,Valid w :=
  ⟨(List.toFinset_card_of_nodup h.nodup).trans h.len,fun w hw=>valid (h.facts w hw).2.2⟩

#print axioms verify
#print axioms merge
#print axioms valid
#print axioms certified
end RectangularH3.U2Jan.Box78
