import WideQuartRegistry34
import WideCores34
import WideBlocks33

/-! The 150 rate records are used only to supply *marked* cores.
Their remaining C widths, even when nonmultiples of four, are
covered by the general stable-band arm theorem. -/
namespace RectangularH3.Wide29.Q4
open Split26
variable {a b c p t u n R : ℕ}

theorem tile (h : Sizes t u) (hv : 65≤4*n) :
    ∃ i j : ℕ, n=t*i+u*j := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ht,hu,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨n,0,by omega⟩
  · exact coin ht ((Nat.mul_le_mul hu (show t-1≤3 by omega)).trans (by omega))
  · rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
    · exact ⟨n/3,0,by omega⟩
    · exact ⟨(n-10)/3,2,by omega⟩
    · exact ⟨(n-5)/3,1,by omega⟩

theorem core (h : Chart a p t) (hv : 65≤4*n) (hr : p*n≤R) :
    Core a 4 p R t := by
  obtain ⟨w,y,hw,he,H⟩ := h
  refine ⟨w,y,?_,he,route_sound small_realized H⟩
  apply le_trans _ hr
  apply Nat.le_of_mul_le_mul_left _ (show 0<4 by decide)
  exact hw.trans ((Nat.mul_le_mul_right p hv).trans_eq (by ring))

theorem pair_piece (ha : 4≤a) (hl : 4≤p) (hu : p+12<4*a)
    (h : Pair a p) (hv : 65≤4*n) (hr : p*n≤R) :
    Piece a (4*n) (tailCap a 4 p R) R (p*n) := by
  obtain ⟨t,u,hs,h₀,h₁⟩ := h
  obtain ⟨i,j,he⟩ := tile hs hv
  have T := (core h₀ hv hr).extend (by decide) (by omega) (by omega) (by omega)
  have U := (core h₁ hv hr).extend (by decide) (by omega) (by omega) (by omega)
  have he' : p*(t*i+u*j) ≤ R := by rwa [←he]
  have hl' : p*(t*i)≤R := by rw [Nat.mul_add] at he';omega
  have hr' : p*(u*j)≤R := by rw [Nat.mul_add] at he';omega
  have H := block_add (block_repeat T i hl') (block_repeat U j hr') he'
  rw [←he] at H
  exact H

theorem quarter_piece (ha : 13≤a) (ha' : a≤24) (hl : 4*a<2*p)
    (hu : p+12<4*a) (hp : p%2≠0) (hv : 65≤4*n) (hr : p*n≤R) :
    Piece a (4*n) (tailCap a 4 p R) R (p*n) :=
  pair_piece (by omega) (by omega) hu (pair_of_bounds ha ha' hl hu hp) hv hr

theorem ratio_of_provider (ha : 2≤a) (hu : p+12<4*a) (hp : p%2≠0) (hv : 65≤b)
    (he : 4*R=p*b) (hc : a*b*c≤(a+b-2+c)*R)
    (g : ∀ i : ℕ, 65≤4*i → (4*a-p)*c≤p*(a-2)+4*(p*i) →
      Piece a (4*i) (tailCap a 4 p (p*i)) (p*i) (p*i)) :
    GridSpan a b c R := by
  have hmod : p*b%4=0 := by rw [←he];omega
  rw [Nat.mul_mod] at hmod
  have hdiv : b%4=0 := by
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h] at hmod <;> omega
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hr : R=p*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
    rw [he];ring
  subst R
  have h := upper_ratio (by omega : 0<n) (show (4*a-p)+p=4*a by omega) hc
  have hD : (4*a-p)*c≤p*(a-2)+4*(p*n) :=
    h.trans_eq (by rw [show a+4*n-2=a-2+4*n by omega];ring)
  have hw : c≤tailCap a 4 p (p*n) :=
    (Nat.le_div_iff_mul_le (by omega : 0<4*a-p)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last hw (complex_of_grid
    (grid_of_realized ((g n hv hD).close le_rfl))))

theorem quarter_ratio (ha : 13≤a) (ha' : a≤24) (hl : 4*a<2*p)
    (hu : p+12<4*a) (hp : p%2≠0) (hv : 65≤b)
    (he : 4*R=p*b) (hc : a*b*c≤(a+b-2+c)*R) :
    GridSpan a b c R :=
  ratio_of_provider (by omega) hu hp hv he hc
    (fun _ hv' _ => quarter_piece ha ha' hl hu hp hv' le_rfl)

#print axioms pair_piece
#print axioms ratio_of_provider
#print axioms tile
#print axioms core
#print axioms quarter_piece
#print axioms quarter_ratio
end RectangularH3.Wide29.Q4
