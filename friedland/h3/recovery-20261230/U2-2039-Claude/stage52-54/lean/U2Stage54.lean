import U2Stage53
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

def check54 (f:ℕ→Bool):ℕ→Bool
  | 0=>true
  | n+1=>check54 f n && f n

theorem read54 {f:ℕ→Bool} {n i:ℕ} (ok:check54 f n=true) (lt:i<n) : f i=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [check54,Bool.and_eq_true] at ok
    by_cases hi:i=n
    · exact hi.symm ▸ ok.2
    exact ih ok.1 (by omega)

def last54 (a b:ℕ) : ℕ := if b<57 then 3*b-(a+b-2) else (a+b-3)/3
def checkD54 (a b d:ℕ):Bool:=
  let l:=a+b-2
  let e:=l+d
  decide (d*d≤e) || covers53 a b l e d (a*b-e)

def checkB54 (a0 b:ℕ):Bool:=
  check54 (fun i=>check54 (checkD54 (a0+i) b) (last54 (a0+i) b+1)) (b+1-a0)

def run54 (a0 b0 n:ℕ):Bool:=
  check54 (fun u=>checkB54 a0 (b0+u)) n

theorem use54 {a b c a0 b0 n:ℕ} (st:Strict a b c) (h:base a b c)
    (ha:a0≤a) (low:b0≤b) (high:b<b0+n)
    (bound:deficit a b c-L a b≤last54 a b) (ok:run54 a0 b0 n=true):
    GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  obtain ⟨hd,eq,sq,_,_⟩:=facts (project h)
  have vol:=(volume st eq).1
  have rb:expected a b c=a*b-deficit a b c:=by omega
  unfold run54 at ok
  have bpass:=read54 ok (i:=b-b0) (by omega)
  rw [Nat.add_sub_of_le low] at bpass
  unfold checkB54 at bpass
  have apass:=read54 bpass (i:=a-a0) (by omega)
  rw [Nat.add_sub_of_le ha] at apass
  have v:=read54 apass (Nat.lt_succ_of_le bound)
  change (decide ((deficit a b c-L a b)*(deficit a b c-L a b)≤L a b+(deficit a b c-L a b)) ||
    covers53 a b (L a b) (L a b+(deficit a b c-L a b)) (deficit a b c-L a b)
      (a*b-(L a b+(deficit a b c-L a b))))=true at v
  rw [←eq,←rb,Bool.or_eq_true,decide_eq_true_eq] at v
  exact pass53 st h eq hd (v.resolve_left (not_le.mpr sq))

#print axioms use54
end RectangularH3.U2Jan
