import U2Implementation86
import U2Assembly77
import U2Global86
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open CentralRate Submission
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
variable {a b c t n s m D z:ℕ} {T:Table}

theorem wired_open (lo : 5≤a) (hi : a≤8) (rt : Rate T a b z)
    (u : Idx T a ↪ Fin n) (c : ℕ) :
    Often fun x => ∀ i, Here T z (blocks u (Interpolate.val x ((Physical.universal n b c).A))) i := by
  let P := fun (i : Fin a) (j : Fin (T.M i.val)) => (Physical.universal n b c).A (u ⟨i,j⟩)
  have onto (f : (i : Fin a) → Fin (T.M i.val) → C b) :
      ∃ x, ∀i,evalRows (P i) x=f i := by
    let Y : Fin n → C b := Function.extend u (fun j => f j.1 j.2) 0
    let x : Physical.Params n b c → ℂ := Sum.elim (fun j=>Y j.1 j.2) (fun _=>0)
    refine ⟨x,fun i => ?_⟩
    funext j k
    simp [evalRows,P,Physical.universal,x,Y,u.injective.extend_apply]
  exact any_rows lo hi rt P onto


def Routed (T:Table) (a b c n z:ℕ) :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧
    (∃ u : Idx T a ↪ Fin n, SlotsOf T a n u ∧
      ∃ D : Assembly T a b z (blocks u V.A), D.Restore) ∧ Applied a z T V x

theorem routed (env : CentralCycle.Params a b c t n s m D)
    (test : ChecksRep (tab a b c t n s m D) a z) (rt : Rate (tab a b c t n s m D) a b z) :
    Routed (tab a b c t n s m D) a b c n z := by
  let R:=tab a b c t n s m D
  let h := fun i:Fin a => tab_ok env test i.isLt
  obtain ⟨x,hx⟩:=(together86 env test).get
  have obtainE (i:Fin a) : ∃ E:Net R a b c n z i.val, Layout R a b c n z i.val E :=
    layout (fit env test i.isLt) rfl (h i)
  choose E f using obtainE
  have run (i:Fin a) := (E i).run_open (h i) ((own R a z i.val).ev x)
    (atU (spareY R a z i.val) x) (hx i)

  have lo:=env.lo
  obtain ⟨u,hu⟩ := label (T:=R) (n:=n) (by omega : 0<a) (fun _ => rfl)
  have flags := wired_open lo env.up rt u c
  have common := all_open (n:=n) (b:=b) (c:=c) (fun j:Fin 0 => Fin.elim0 j)
  obtain ⟨y,⟨d,e,k,_⟩,g,r⟩:=(common.both (flags.both (Often.all run))).get
  let V:=Physical.read y (Physical.universal n b c)
  obtain ⟨F⟩ := assemble g
  refine ⟨V,x,d,e,k,⟨u,hu,F,F.restore⟩,?_⟩
  intro i
  have det:=(r i).1
  exact ⟨h i,E i,f i,det,(E i).independent_basic V.A det,(E i).geometric V.A det,
    (E i).pair.projected _ _ _ _ (r i).2⟩


def RoutedBand (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧ Routed T a b c n z

theorem routed_high (co : Core a b t) (hi : High a b t) : RoutedBand a b t := by
  obtain ⟨lo,up,hb,ht,hu,_,_⟩ := co
  obtain ⟨_,z,small,dv,test,local86⟩ := hi
  let L := a+b-2
  let c := L+t
  let r0 := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r0/a
  let D := 2*m-b
  let s := r0*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have rt : t≤b := by omega
  have rr : r0=(a*b*c+(L+c-1))/(L+c) := by
    rw [show L+c=2*L+t by omega]
  obtain ⟨deficit,bd,ss⟩ := CentralRounding.rounded lo hb hl rr rfl (show s=_ from rfl)
  obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have dl : b+D=2*m := by unfold D;omega
  have env : CentralCycle.Params a b c t r0 s m D :=
    ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩

  have he : expected a b (a+b-2+t)=r0 := (LowLayout.expect lo).symm
  unfold RoutedBand
  dsimp only
  rw [he]
  exact ⟨z,small,dv,test,local86,routed env test (rate lo test)⟩
theorem realized (co : Core a b t) (edge : ¬Edge a b t) (frac : 43*b<100*t) :
    RoutedBand a b t := by
  apply routed_high co
  exact (cases_of_left co edge).resolve_left (fun low => Nat.not_le.mpr frac low.1)


theorem routed8 : RoutedBand 8 20000 13337 := by
  obtain ⟨co,edge,_,high⟩ := high_nonempty
  exact realized co edge high.1

#print axioms routed
#print axioms realized
#print axioms routed8
end
end RectangularH3.U2Jan.High77
