import AxisFreeBlocks
import PairGhost39
import WideMatrixTail30
import Mathlib.Data.Fin.Tuple.Basic
import NodalWitness
import AxisPivotBlock
import Early39Boundary
import AxisMultiProfile
import Mathlib.Algebra.BigOperators.Fin
import WideInteger37

/-! From actual Gale blocks to simultaneous mixed interpolation.
Only p of the p+g labels carry a third factor; all p+g still impose
their radial equations. The p true factors are kernel coordinates.
The remaining g complete third arms are then dropped to marked ghosts. -/
namespace RectangularH3.AxisGraph
open Nodal Gale Split26
open scoped Matrix
noncomputable section
variable {a b c p g R h : ℕ}

private theorem surjective_fixed
    (x : Fin R → Fin a → ℂ) (y : Fin R → Fin b → ℂ) (z : Fin R → Fin c → ℂ)
    (hd : ∀ F : Nodal.Dual a b c, (∀ t, Ann x y t (mix (z t) F)) → F=0) :
    Function.Surjective (tangentMatrix x y z).mulVec := by
  apply (Contact.mulVec_injective_iff_transpose_surjective (tangentMatrix x y z)ᵀ).mp
  intro u v huv
  have he : (tangentMatrix x y z)ᵀ.mulVec (u-v) = 0 := by
    rw [Matrix.mulVec_sub,huv,sub_self]
  have hz := hd _ (dual_equations x y z _ he)
  apply sub_eq_zero.mp
  funext ⟨i,j,k⟩
  exact congrFun (congrFun (congrFun hz k) j) i

theorem Block.ghosts (H : Block a b (p+g) p h) (hc : c+h≤p) :
    NatRealized a b c p 0 0 g := by
  let s : Fin p ↪ Fin (p+g) := ⟨Fin.castAdd g,by
    intro i j e
    exact Fin.ext (congrArg (fun w : Fin (p+g) => w.val) e)⟩
  obtain ⟨M,x,y,hM⟩ := H s
  let L₀ : Matrix (Fin h) (Fin p) ℂ := M
  let K := LinearMap.ker L₀.mulVecLin
  have hdim : c ≤ Module.finrank ℂ K := by
    have hr := L₀.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
    have hb : Module.finrank ℂ (LinearMap.range L₀.mulVecLin) ≤ Fintype.card (Fin h) :=
      L₀.rank_le_card_height
    rw [Fintype.card_fin] at hb
    unfold K
    omega
  let e := Fin.castLEEmb hdim
  let u := Module.finBasis ℂ K
  let z : Matrix (Fin p) (Fin c) ℂ := fun i k => (u (e k)).val i
  let Z : Fin (p+g) → Fin c → ℂ := Fin.append z (fun _ : Fin g => 0)
  have hZ (i : Fin p) : Z (s i)=z i := Fin.append_left _ _ _
  have hL : L₀*z = 0 := by
    ext j k
    have hz : L₀.mulVec (u (e k)).val = 0 := (u (e k)).property
    exact congrFun hz j
  apply Pair39.Ghost.drop_zero x y Z
  · intro j k
    exact congrFun (Fin.append_right (fun i => z i) (fun _ : Fin g => (0 : Fin c → ℂ)) j) k
  apply surjective_fixed
  intro F hF
  have hf (i : Fin p) : Ann x y (s i) (mix (z i) F) := hZ i ▸ hF (s i)
  have hs (j : Fin h) (k : Fin b) (l : Fin a) :
      ∑ i, M j i * mix (z i) F k l = 0 := by
    let f : Fin c → ℂ := fun t => F t k l
    change L₀.mulVec (z.mulVec f) j = 0
    rw [Matrix.mulVec_mulVec,hL,Matrix.zero_mulVec]
    rfl
  have hz := hM _ hf hs
  have hi := u.linearIndependent.comp e e.injective
  funext t k l
  have hker : ∑ i, F i k l • u (e i) = 0 := by
    apply Subtype.ext
    change K.subtype (∑ i, F i k l • u (e i)) = 0
    rw [map_sum]
    simp_rw [map_smul]
    funext i
    have hh := congrFun (congrFun (hz i) k) l
    simpa only [mix,z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Pi.zero_apply,
      Submodule.subtype_apply] using hh
  exact Fintype.linearIndependent_iff.mp hi (fun i => F i k l) hker t

theorem Block.piece (H : Block a b R p h) (hc : c+h≤p) (hp : p≤R) :
    Wide29.Piece a c b R p := by
  have h' : Block a b (p+(R-p)) p h := by rwa [Nat.add_sub_of_le hp]
  exact realized_bc (h'.ghosts hc)

#print axioms Block.ghosts
#print axioms Block.piece
end
end RectangularH3.AxisGraph


/-! Exact ghost templates, with no rank certificate or general-position
axiom. The seed equations are checked here; extension in (a,b) is a
separate geometric operation. -/
namespace RectangularH3.AxisGraph
open Nodal Split26
variable {A B Q P z a b k h u d s : ℕ}

theorem near_one (hq : 5≤Q) : NatRealized 3 (Q-1) Q (Q+1) 0 0 (Q-5) := by
  refine Block.ghosts (h:=1) ?_ le_rfl
  intro j
  have hs : Fintype.card (Fin (Q+1+(Q-5))) = (0+2)*(Q-2) := by
    rw [Fintype.card_fin];omega
  obtain ⟨x,y,H⟩ := direct_list (w:=3) (m:=Q-2) (n:=0)
    (by omega) le_rfl (by omega) hs j (by rw [Fintype.card_fin];omega)
  rw [show Q-1=Q-2+1 by omega]
  refine ⟨fun _ _ => 1,x,y,?_⟩
  intro F hF ht
  exact H _ hF (fun j i => by simpa only [one_mul] using ht 0 j i)

theorem near_one_volume (hq : 5≤Q) :
    3*(Q-1)*Q=(Q+1)*(3+(Q-1)-2)+Q*(Q+1+(Q-5)) := by
  rw [show 3+(Q-1)-2=Q by omega,Nat.mul_comm Q (Q+1+(Q-5)),←Nat.add_mul]
  exact congrArg (· * Q) (by omega)

theorem near_pivot (ha : 4≤A) (hb : A≤B) (hh : 3≤h) (hk : 3≤k)
    (hq : Q=h*k+1) (hl : L A B=Q) (hw : k+(h+1)≤B)
    (he : A*B=Q+h+z+(Q+h)) (hR : B≤Q+h+z) :
    NatRealized A B Q (Q+h) 0 0 z := by
  have H := Pivot.block ha hb hh hk hw (hl.trans hq)
    (show A*B=Q+h+z+(L A B+h) by rw [hl];exact he) hR
  rw [show h*(k+1)+1=Q+h by rw [hq,Nat.mul_add,Nat.mul_one];omega] at H
  exact H.ghosts le_rfl

theorem near_seam (ha : 4≤A) (hb : A≤B) (hd : 3≤d)
    (hs : 2≤s) (hsd : s≤d) (hk : 3≤k) (hks : s≤k+1) (huk : u≤k)
    (hl : L A B=d*k+s) (hp : P=Q+h) (hq : Q=h*k+u)
    (he : A*B=P+z+(L A B+d))
    (hu : 0<u) (hle : u≤s) (hdeal : d*u=h*s)
    (hsize : Many.toll d ≤ z+1) :
    NatRealized A B Q P 0 0 z := by
  have hn : h*(k+1)+u=P := by rw [hp,hq,Nat.mul_add,Nat.mul_one];omega
  have hm : h*s-(u-1)*d=d := by
    rw [←hdeal,Nat.mul_comm d u,Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right d hu
    rw [Nat.one_mul] at this
    omega
  have H := Many.seam_block ha hb hd hs hsd hk hks huk hl he hu hle hdeal.le
    (by rw [hn,hm];omega)
  rw [hn] at H
  exact H.ghosts hp.ge

theorem near_two (ha : 4≤A) (hb : A≤B)
    (hQ : 7≤Q) (ho : Q%2=1) (hl : L A B=2*Q)
    (he : A*B=Q+2+z+(2*Q+4)) : NatRealized A B Q (Q+2) 0 0 z := by
  have hA : 4*(A+B)≤A*B+16 := by
    have hx : (A-4+4)*(B-4+4)+16=(A-4)*(B-4)+4*((A-4+4)+(B-4+4)) := by ring
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hb)] at hx
    omega
  apply near_seam (d:=4) (s:=2) (k:=Q/2) (h:=2) (u:=1) ha hb
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (by omega) rfl (by omega) (by rw [hl];exact he)
    (by decide) (by decide) (by decide)
  change 6≤z+1
  unfold L at hl
  omega

#print axioms near_one
#print axioms near_one_volume
#print axioms near_pivot
#print axioms near_seam
#print axioms near_two
end RectangularH3.AxisGraph


/-! Integer filling of colour bins for the actual Gale construction.
The seat counts differ by at most one. Mark counts need not be equal
or differ by at most one. All marks and seats are realized in the
same configuration by the genuine profile theorem. -/
namespace RectangularH3.AxisGraph
variable {a b R d p h i j k : ℕ}

private theorem between {n total : ℕ} (l r : Fin n → ℕ) (hle : ∀ i,l i≤r i)
    (hl : ∑ i, l i ≤ total) (hr : total≤ ∑ i, r i) :
    ∃ m : Fin n → ℕ, (∑ i,m i)=total ∧ ∀ i, l i≤m i ∧ m i≤r i := by
  induction n generalizing total with
  | zero =>
    have hz : total=0 := by simpa using hr
    exact ⟨l,by simp [hz],fun i => Fin.elim0 i⟩
  | succ n ih =>
    let L := ∑ i : Fin n, l i.succ
    let U := ∑ i : Fin n, r i.succ
    have hLU : L≤U := Finset.sum_le_sum (fun i _ => hle i.succ)
    rw [Fin.sum_univ_succ] at hl hr
    have h₀ := hle 0
    let x := max (l 0) (total-U)
    have hx : l 0≤x ∧ x≤r 0 ∧ x≤total ∧ L≤total-x ∧ total-x≤U := by
      change l 0+L≤total at hl
      change total≤r 0+U at hr
      dsimp only [x]
      omega
    obtain ⟨m,hm,hf⟩ := ih (fun i => l i.succ) (fun i => r i.succ)
      (fun i => hle i.succ) hx.2.2.2.1 hx.2.2.2.2
    refine ⟨Fin.cons x m,?_,?_⟩
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,hm]
      exact Nat.add_sub_of_le hx.2.2.1
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using And.intro hx.1 hx.2.1
    | succ i => simpa only [Fin.cons_succ] using hf i

def quota (p h k : ℕ) := max 1 (p-h*(k+1))

theorem two_bins (hc : d+1=i+j) (hn : p≤b)
    (h₀ : quota p h k≤k) (h₁ : quota p h (k+1)≤k+1)
    (hl : i*quota p h k+j*quota p h (k+1)≤p)
    (hu : p ≤ i*k+j*(k+1)) (hw : i*k+j*(k+1)≤b+(a-3)) :
    Profile a b d p h := by
  refine ⟨hn,?_⟩
  rw [hc]
  let K := Fin.append (fun _ : Fin i => k) (fun _ : Fin j => k+1)
  let F (g : Fin (i+j)) := quota p h (K g)
  have hF (g : Fin (i+j)) : F g≤K g := by
    refine Fin.addCases ?_ ?_ g
    · intro t
      simpa only [F,K,Fin.append_left] using h₀
    · intro t
      simpa only [F,K,Fin.append_right] using h₁
  have hs : (∑ g,K g)=i*k+j*(k+1) := by
    rw [Fin.sum_univ_add]
    simp only [K,Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hl' : (∑ g,F g)≤p := by
    rw [Fin.sum_univ_add]
    simpa only [K,F,Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hl
  obtain ⟨m,hm,hf⟩ := between F K hF hl' (hu.trans_eq hs.symm)
  refine ⟨m,K,hm,hs.trans_le hw,?_⟩
  intro g
  obtain ⟨hlo,hhi⟩ := hf g
  unfold F quota at hlo
  exact ⟨by omega,hhi,by omega⟩

theorem two_bins_block (ha : 4≤a) (hR : a*b=R+(L a b+d))
    (hc : d+1=i+j) (hn : p≤b)
    (h₀ : quota p h k≤k) (h₁ : quota p h (k+1)≤k+1)
    (hl : i*quota p h k+j*quota p h (k+1)≤p)
    (hu : p ≤ i*k+j*(k+1)) (hw : i*k+j*(k+1)≤b+(a-3)) :
    Block a b R p h :=
  block_profile ha hR (two_bins hc hn h₀ h₁ hl hu hw)

#print axioms two_bins
#print axioms two_bins_block
end RectangularH3.AxisGraph


/-! Exact integer-density and one-mark profile seeds. Neither route
uses a sampled matrix. The first route uses every arm of an ordinary
integer pane, and a rotated pane gives either orientation. The second
route puts one mark in every colour and has no exchange fee. -/
namespace RectangularH3.AxisGraph
open Wide29 Split26
variable {A B q p t z k h d : ℕ}

theorem integer_seed (hb : 3≤B) (hp : t*B=p)
    (hr : (t=1 ∧ 1+(A-1)*(q-1)≤p) ∨
      (2≤t ∧ 2*t≤A ∧ 2*t≤q ∧ (B%2=0 ∨ 2*t<A ∨ 2*t<q) ∧
        (A-t)*q≤t*(A-2)+p)) (ha : 3≤A) :
    NatRealized A B q p 0 0 0 := by
  suffices H : Wide29.Piece A B q p (t*B) from H.close hp.le
  rcases hr with ⟨rfl,h⟩|⟨ht,hl,hu,ho,h⟩
  · exact (Wide29.Piece.matrix (by omega : 1≤A) h).copies B hp.le
  exact IntegerPane.paid ht hl hu (by omega) ho hp.le h

theorem uniform_seed (ha : 4≤A) (hn : p≤B) (hc : (d+1)*k≤B+(A-3))
    (hp : p=d+1) (h₁ : 1≤k) (hr : A*B=p+z+(L A B+d))
    (hb : p≤1+h*(k+1)) (hq : q+h≤p) : NatRealized A B q p 0 0 z := by
  have H : Profile A B d p h := by
    refine ⟨hn,fun _ => 1,fun _ => k,?_,?_,fun _ => ⟨le_rfl,h₁,hb⟩⟩
    · simp [hp]
    · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
        hc
  exact (block_profile ha hr H).ghosts hq

#print axioms integer_seed
#print axioms uniform_seed
end RectangularH3.AxisGraph
