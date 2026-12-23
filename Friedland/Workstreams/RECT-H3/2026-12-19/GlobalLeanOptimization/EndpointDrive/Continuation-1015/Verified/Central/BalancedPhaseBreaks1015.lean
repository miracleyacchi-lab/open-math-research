import ExactBalancedWindow1015
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- There are at most seven exact phase breakpoints at length six.
When n*R is divisible by a, the breakpoint is 0. -/
def phaseBreak1015 (a R : ℕ) (j : Fin 7) : ℕ :=
  (a-j.val*R%a)%a

/-- Every arbitrary phase lies in the same exact six-word chamber as one
of the seven breakpoint phases. Simultaneous floor equality for all n≤6. -/
theorem phase_break_cover1015 {a R p : ℕ} (ha : 0<a) (hp : p<a) :
    ∃ j : Fin 7, ∀ n : Fin 7,
      (p+n.val*R)/a=(phaseBreak1015 a R j+n.val*R)/a := by
  classical
  let S:=Finset.univ.filter (fun j : Fin 7=>phaseBreak1015 a R j≤p)
  have h0 : (0 : Fin 7)∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (a-0*R%a)%a≤p
    simp
  obtain ⟨j,hj,hmax⟩:=Finset.exists_mem_eq_sup S ⟨0,h0⟩ (phaseBreak1015 a R)
  have hjp : phaseBreak1015 a R j≤p := (Finset.mem_filter.mp hj).2
  refine ⟨j,fun n=>?_⟩
  let z:=n.val*R%a
  let v:=n.val*R/a
  let q:=phaseBreak1015 a R j
  have hz : z<a := Nat.mod_lt _ ha
  have hq : q<a := Nat.mod_lt _ ha
  have he : n.val*R=a*v+z := by dsimp [v,z]; rw [Nat.add_comm,Nat.mod_add_div]
  have hd (x : ℕ) : (x+n.val*R)/a=v+(x+z)/a := by
    rw [he,show x+(a*v+z)=a*v+(x+z) by ac_rfl,Nat.mul_add_div ha]
  rw [hd,hd]
  change v+(p+z)/a=v+(q+z)/a
  congr 1
  by_cases hP : a≤p+z
  · have hB : phaseBreak1015 a R n≤p := by
      change (a-z)%a≤p
      have hZ : 0<z := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hn : n∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ n,hB⟩
    have hle : phaseBreak1015 a R n≤q := by
      change phaseBreak1015 a R n≤phaseBreak1015 a R j
      rw [←hmax]
      exact Finset.le_sup (f:=phaseBreak1015 a R) hn
    change (a-z)%a≤q at hle
    have hZ : 0<z := by omega
    rw [Nat.mod_eq_of_lt (by omega)] at hle
    have hp1 : (p+z)/a=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hq1 : (q+z)/a=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hp1,hq1]
  · have hp0 : (p+z)/a=0 := Nat.div_eq_of_lt (by omega)
    have hq0 : (q+z)/a=0 := Nat.div_eq_of_lt (by omega)
    rw [hp0,hq0]

theorem phase_word_break_cover1015 {a R : ℕ} (ha : 0<a)
    {w : Fin 6→Fin 2} (h : PhaseWord6Allowed1015 a R w) :
    ∃ j : Fin 7, ∀ n : Fin 6,
      R/a+(w n).val =
        (phaseBreak1015 a R j+(n.val+1)*R)/a-
          (phaseBreak1015 a R j+n.val*R)/a := by
  obtain ⟨p,hp,hw⟩:=h
  obtain ⟨j,hj⟩:=phase_break_cover1015 ha hp
  refine ⟨j,fun n=>?_⟩
  have h0:=hj ⟨n.val,by have:=n.isLt;omega⟩
  have h1:=hj ⟨n.val+1,by have:=n.isLt;omega⟩
  change (p+n.val*R)/a=_ at h0
  change (p+(n.val+1)*R)/a=_ at h1
  rw [hw n,h0,h1]

#print axioms phase_break_cover1015
#print axioms phase_word_break_cover1015
end RectangularH3.EarlyTransport46
