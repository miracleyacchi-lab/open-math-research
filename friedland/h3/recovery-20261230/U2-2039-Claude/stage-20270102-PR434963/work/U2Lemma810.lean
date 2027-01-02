import U2RepeatedLarge
import U2RepeatedSmall
import U2RepMatrix

namespace RectangularH3.U2Jan.Repeat
open RectangularH3.DuetU2 Module Submodule Matrix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
variable {p P q d K l e : ℕ} {σ : Type}

theorem witness (hp : p≤P) (hk : d+1<K) (cap : K+3≤p)
    (gap : 3*q<P+q-l) (top : 2*(P+q)≤5*l) :
    Real p P q K l d (target P q K l d) := by
  have bound : min K (((P+q)*(d+1)+l-1)/l) + 3≤p :=
    Nat.le_trans (Nat.add_le_add_right (min_le_left _ _) _) cap
  rcases le_or_gt (P+q) (2*l) with h|h
  · exact repeatedSmall hp rfl gap h hk bound
  exact repeatedLarge hp rfl gap h top hk bound

def Good (hp : p≤P) (M : Frame ℂ p P q K l d) :=
  Function.Injective M.s ∧ finrank ℂ (span ℂ (Set.range M.w))=d ∧
  finrank ℂ (span ℂ (Set.range M.f))=d+1 ∧
  ∀ c : Fin P → ℂ, finrank ℂ (space hp M c)=target P q K l d

/-- The generic assertion can be pulled back through any polynomial family
    of data having all the specializations needed by the minor tests. -/
theorem generic_of_point (hp : p≤P) (A : Frame (Poly σ) p P q K l d)
    (pt : ∃ x, Function.Injective (atX A x).s ∧
      target P q K l d ≤ finrank ℂ (space hp (atX A x) 0))
    (w : ∃ x, finrank ℂ (span ℂ (Set.range (atX A x).w))=d)
    (f : ∃ x, finrank ℂ (span ℂ (Set.range (atX A x).f))=d+1) :
    Often fun x => Good hp (atX A x) := by
  obtain ⟨x,hs,hr⟩ := pt
  have inj := Often.injective A.s ⟨x,hs⟩
  have rk := Often.mat (k:=target P q K l d) (mat hp A)
    ⟨x,by rw [eval_rank hp A x hs 0]; exact hr⟩
  apply (inj.both ((Often.full A.w w).both ((Often.full A.f f).both rk))).mono
  rintro y ⟨hy,hw,hf,hb⟩
  refine ⟨hy,hw,hf,fun c => le_antisymm (upper hp _ c) ?_⟩
  rw [eval_rank hp A y hy c] at hb
  exact hb

theorem family (hp : p≤P) (hk : d+1<K) (cap : K+3≤p)
    (gap : 3*q<P+q-l) (top : 2*(P+q)≤5*l)
    (A : Frame (Poly σ) p P q K l d) (onto : Function.Surjective (atX A)) :
    Often fun x => Good hp (atX A x) := by
  obtain ⟨_,s,v,c,Y,z,W,F,Z,hs,hw,hr⟩ := witness hp hk cap gap top
  obtain ⟨w,he⟩ := chooseBasis W hw
  let D : Frame ℂ p P q K l d := ⟨s,v,Y,z,w,F,Z⟩
  obtain ⟨x,hx⟩ := onto D
  apply generic_of_point
  · refine ⟨x,by rw [hx];exact hs,?_⟩
    rw [hx,←plain_span,plain_span hp D c]
    unfold D space
    dsimp only
    rw [he];exact hr
  · refine ⟨x,?_⟩
    rw [hx]; change finrank ℂ (span ℂ (Set.range w))=d
    rw [he,hw]
  obtain ⟨b,hb⟩ := standard (show d+1≤K by omega)
  obtain ⟨y,hy⟩ := onto {D with f:=b}
  exact ⟨y,by rw [hy];exact hb⟩

inductive Var (p P q K l d : ℕ) where
  | slope (i : Fin P)
  | speed (i : Fin P)
  | y (i : Fin P) (j : Fin K)
  | z (i : Fin P) (j : Fin l)
  | coeff (i : Fin d) (j : Fin p)
  | common (i : Fin (d+1)) (j : Fin K)
  | extra (i : Fin q) (j : Fin l)

def universal (p P q K l d : ℕ) : Frame (Poly (Var p P q K l d)) p P q K l d :=
  ⟨fun i => .X (.slope i), fun i => .X (.speed i), fun i j => .X (.y i j),
   fun i j => .X (.z i j), fun i j => .X (.coeff i j), fun i j => .X (.common i j),
   fun i j => .X (.extra i j)⟩

def params (M : Frame ℂ p P q K l d) : Var p P q K l d → ℂ
  | .slope i => M.s i
  | .speed i => M.v i
  | .y i j => M.y i j
  | .z i j => M.z i j
  | .coeff i j => M.w i j
  | .common i j => M.f i j
  | .extra i j => M.t i j

theorem at_params (M : Frame ℂ p P q K l d) :
    atX (universal p P q K l d) (params M)=M := by
  unfold atX evD; simp [universal,params]

/-- V24 §8.60-8.62. All the vectors of a *single* (d+1)-frame F are used
    with each of the q third vectors. Generic equality, with rank d for
    the coefficient space and d+1 for the common second space. -/
theorem lemma810 (hk : d+1<K) (cap : K+3≤p) (gap : 3*q+1≤p-l)
    (top : 2*(p+e+q)≤5*l) :
    Often fun x => Good (Nat.le_add_right p e) (atX (universal p (p+e) q K l d) x) :=
  family _ hk cap (by omega) top _ (fun M => ⟨params M,at_params M⟩)

theorem lemma810_exists (hk : d+1<K) (cap : K+3≤p) (gap : 3*q+1≤p-l)
    (top : 2*(p+e+q)≤5*l) :
    ∃ (s v : Fin (p+e) → ℂ) (Y : Fin (p+e) → Fin K → ℂ)
      (z : Fin (p+e) → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
      (F : Fin (d+1) → Fin K → ℂ) (Z : Fin q → Fin l → ℂ),
      Function.Injective s ∧ finrank ℂ W=d ∧ finrank ℂ (span ℂ (Set.range F))=d+1 ∧
      ∀ c, finrank ℂ (span ℂ (cols (Nat.le_add_right p e) s v c Y z W F Z)) =
         min ((p+e+q)*(d+1)) (K*l) := by
  obtain ⟨x,hx⟩ := (lemma810 hk cap gap top).get
  let M := atX (universal p (p+e) q K l d) x
  exact ⟨M.s,M.v,M.y,M.z,span ℂ (Set.range M.w),M.f,M.t,hx⟩

#print axioms witness
#print axioms family
#print axioms lemma810
#print axioms lemma810_exists
end
end RectangularH3.U2Jan.Repeat
