import AllMarkedShortArithmeticGrid0812
namespace RectangularH3.Backwards107

/-- With both selected donors marked and positive available basic
counts, (75) reduces to the directed difference inequality for the
mark amounts. No natural subtraction clipping is assumed away: the
strictly positive δ lower bound is explicit. -/
theorem marked_short_upper_difference_iff0853
    {R mg mp mi di dj yi yj total : ℕ}
    (hdi : 0<di) (hdj : 0<dj)
    (hbi : 3≤mi-yi/di-1) :
    let qi:=yi/di
    let qj:=yj/dj
    let ri:=yi%di
    let rj:=yj%dj
    let p:=mi-qi-1
    let core:=((p+1)*(di+1)-ri)+(qj*(dj+1)+(rj+1))
    core<total →
    (total≤core+(R-mg-mp-p-1-qj-1) ↔
      total+mg+mp+yi≤R+mi*di+yj) := by
  dsimp only
  intro hpos
  let qi:=yi/di
  let qj:=yj/dj
  let ri:=yi%di
  let rj:=yj%dj
  let p:=mi-qi-1
  let core:=((p+1)*(di+1)-ri)+(qj*(dj+1)+(rj+1))
  change core<total at hpos
  change 3≤p at hbi
  change total≤core+(R-mg-mp-p-1-qj-1) ↔
      total+mg+mp+yi≤R+mi*di+yj
  have hp : p+1=mi-qi := by dsimp only [p] at *; omega
  have hi1 : 1≤mi-qi := by dsimp only [p] at hbi; omega
  have hqi : qi≤mi := by dsimp only [p] at hbi; omega
  have hri : ri<di := Nat.mod_lt _ hdi
  have hrj : rj<dj := Nat.mod_lt _ hdj
  have hiDecomp : ri+di*qi=yi := Nat.mod_add_div _ _
  have hjDecomp : rj+dj*qj=yj := Nat.mod_add_div _ _
  have hiProd : qi*(di+1)+ri=yi+qi := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm qi di]
    omega
  have hjProd : qj*(dj+1)+rj=yj+qj := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm qj dj]
    omega
  have hProdLow : ri≤(mi-qi)*(di+1) := by
    have hmul:=Nat.mul_le_mul_right (di+1) hi1
    simp only [Nat.one_mul] at hmul
    omega
  have hProdSplit : (mi-qi)*(di+1)+qi*(di+1)=mi*(di+1) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hqi]
  have hCore : core+yi+qi=mi*(di+1)+yj+qj+1 := by
    dsimp only [core]
    rw [hp]
    omega
  rw [Nat.mul_add,Nat.mul_one] at hCore
  dsimp only [p] at *
  omega

#print axioms marked_short_upper_difference_iff0853
end RectangularH3.Backwards107
