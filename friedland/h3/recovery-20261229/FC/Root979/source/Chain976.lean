import Rank975
import Strict972
import Sum973
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000

theorem chain976 {E R I L:Type} [Fintype E] [Fintype R] [Fintype L] [Fintype I]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ) (M:Matrix E I ℂ)
    (same:range R0.mulVecLin=paperPhysicalS2135 T M) (sz:Fintype.card I=3466)
    (e:Fintype.card E=1745) (p:finrank ℂ (ker R0ᵀ.mulVecLin)=1727)
    (weight:∀i,(Mᵀ*T i).rank=216)
    (cap:finrank ℂ (paperOwnerEvalSpan2135 R0 T)≤30220) :
    let Z:=ker R0ᵀ.mulVecLin
    let C (i:I):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
    let S:=range R0.mulVecLin
    (∀n≤10,∀u v:Fin n↪I,finrank ℂ (⊤⊓⨅k,C (u k) : Submodule ℂ Z)=finrank ℂ (⊤⊓⨅k,C (v k) : Submodule ℂ Z)) →
    (∀u:Fin 9↪I, (⊤⊓⨅k,C (u k) : Submodule ℂ Z)=⊥) →
    (∀n:ℕ,0<n→n<9→∀u:Fin n↪I,0<finrank ℂ (⊤⊓⨅k,C (u k) : Submodule ℂ Z) →
      n*2≤finrank ℂ (⨆k,S⊓range (T (u k)).mulVecLin : Submodule ℂ (E→ℂ))) →
    (∀a:I,∀(J:Finset I),a∉J → ∀W:Submodule ℂ Z,(∀i∈J,W≤C a⊔C i) →
       finrank ℂ W+min 216 J.card≤finrank ℂ Z) → False := by
  classical
  intro Z C S uni terminal direct loss
  have sm:finrank ℂ S=18:=(dim975 R0 e p).1
  have size(i:I):finrank ℂ (C i)=1511:=by
    have u:=paper_actual_enlarged_owner_dim_p60 R0 T M same i
    change (Mᵀ*T i).rank+finrank ℂ (C i)=finrank ℂ (ker R0ᵀ.mulVecLin) at u
    rw [weight i,p] at u
    omega
  have live(i:I):∃u:S,u≠0 ∧ u.val∈range (T i).mulVecLin:=by
    let v:Fin 1↪I:=⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩
    have q:0<finrank ℂ (⊤⊓⨅k,C (v k) : Submodule ℂ Z):=by
      change 0<finrank ℂ (⊤⊓⨅_k:Fin 1,C i : Submodule ℂ Z)
      rw [iInf_const,top_inf_eq,size]
      decide
    have t:=direct 1 (by decide) (by decide) v q
    change 1*2≤finrank ℂ (⨆_k:Fin 1,S⊓range (T i).mulVecLin : Submodule ℂ (E→ℂ)) at t
    rw [iSup_const] at t
    exact live975 R0 T i (lt_of_lt_of_le (by decide:0<1*2) t)
  obtain ⟨s,b,o,hs,ho,exclude⟩:=paper_true_unused_sequence0031 R0 T M same 9 (by omega)
  let Φ:=paperOwnerEvalSpan2135 R0 T
  let V:=paperFlagSpace0031 C s
  let P (j:ℕ):=finrank ℂ (Φ⊓paperPhiFlagP60 R0 (V j) : Submodule ℂ _)
  let v (j:ℕ):=finrank ℂ (V j)
  let H (j:ℕ):=finrank ℂ (⨆k:Fin j,S⊓range (T (s k.val)).mulVecLin : Submodule ℂ (E→ℂ))
  let A (j:ℕ):=v j-v (j+1)
  have dec : ∀j<9,A (j+1)≤A j:=(paper_original_flag_49_row_sum0031 R0 T 9 s hs b o ho exclude uni).1
  have last:v 9=0:=by
    have eq:V 9=⊥:=terminal (paperFlagPrefix0031 s hs (by decide:9≤10))
    unfold v;rw [eq,finrank_bot]
  have succ (j:ℕ) : V (j+1)=V j⊓C (s j):=paper_flag_space_succ0031 C s j
  have zero:V 0=⊤:=by
    apply top_unique
    exact le_inf le_top (le_iInf (fun j:Fin 0=>Fin.elim0 j))
  have fst:V 1=C (s 0):=by rw [succ 0,zero,top_inf_eq]
  have snd:V 2= C (s 0)⊓C (s 1):=by rw [succ 1,fst]
  have one:v 1=1511:=by unfold v;rw [fst,size]
  have mono:∀j<10,v (j+1)≤v j:=by
    intro j _
    apply Submodule.finrank_mono
    rw [succ j];exact inf_le_left
  have wide:100≤A 1:=steep973 last one mono dec
  have rate:∀i,i≠s 0→finrank ℂ (C i)-finrank ℂ (C (s 0)⊓C i : Submodule ℂ Z)=A 1:=by
    unfold A v
    rw [fst,snd]
    exact rank975 R0 T s hs uni
  have top:=strict972 R0 T b o ho live (s 0) (fun j=>exclude j 0 (by decide)) sz sm p (A 1)
    wide size rate (loss _)
  have hi:A 1*18+P 1<P 0:=by
    unfold P;rw [zero,fst,←sm];exact top
  have step:=layer974 R0 T s hs b o ho exclude uni dec
  have hstep:∀j,j<9→A (j+1)*18+(A j-A (j+1))*H j+P (j+1)≤P j:=by
    rw [←sm];exact step
  have amount:∀j,0<j→j<9→0<v j→j*2≤H j:=by
    intro j pos low nz
    exact direct j pos low (paperFlagPrefix0031 s hs (by omega:j≤10)) nz
  have init:H 0=0:=by unfold H;rw [iSup_of_empty,finrank_bot]
  exact sum973 last one mono dec amount init hi hstep ((Submodule.finrank_mono inf_le_left).trans cap)
#print axioms chain976
end
end RectangularH3.PaperPencil
