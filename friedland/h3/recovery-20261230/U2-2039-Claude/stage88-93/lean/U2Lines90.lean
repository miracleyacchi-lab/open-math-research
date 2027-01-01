import U2View89
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77

def lineMap90 (K:ℕ) (i:Fin l):(Fin K→ℂ)→ₗ[ℂ]Tx82 K l where
  toFun y:=tensor y (Pi.single i 1)
  map_add' y z:=by funext a b; simp [tensor,add_mul]
  map_smul' c y:=by funext a b; simp [tensor,mul_assoc]

def line90 (K:ℕ) (i:Fin l):=LinearMap.range (lineMap90 K i)

theorem line_dim90 (K:ℕ) (i:Fin l):finrank ℂ (line90 K i)=K:=by
  have inj:Function.Injective (lineMap90 K i):=by
    intro y z e
    funext a
    simpa [lineMap90,tensor] using congrFun (congrFun e a) i
  rw [line90,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

theorem line_pair90 (K:ℕ) {i j:Fin l} (h:i≠j):
    finrank ℂ ↥(line90 K i ⊔ line90 K j)=2*K:=by
  have ds:Disjoint (line90 K i) (line90 K j):=by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y,rfl⟩ ⟨z,hz⟩
    have hy:y=0:=by
      funext a
      simpa [lineMap90,tensor,Pi.single_eq_of_ne h] using (congrFun (congrFun hz a) i).symm
    rw [hy,map_zero]
  have t:=Submodule.finrank_sup_add_finrank_inf_eq (line90 K i) (line90 K j)
  rw [ds.eq_bot,finrank_bot,line_dim90,line_dim90] at t
  omega

theorem remove90 (K:ℕ) (i:Fin l) (f:Fin m↪Fin l) (hf:∀j,f j≠i):
    line90 K i≤LinearMap.ker (keep89 K f):=by
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.mem_ker]
  funext a j
  change y a*(Pi.single i 1:Fin l→ℂ) (f j)=0
  rw [Pi.single_eq_of_ne (hf j),mul_zero]

theorem add_ker90 {V V':Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (S D:Submodule ℂ V) (F:V→ₗ[ℂ]V') (h:D≤LinearMap.ker F):
    finrank ℂ D + finrank ℂ (S.map F) ≤ finrank ℂ ↥(S ⊔ D):=by
  rw [←proj81 F (S ⊔ D),add_comm (finrank ℂ D)]
  exact Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono le_sup_left))
    (Submodule.finrank_mono (le_inf le_sup_right h))

def low90 (m:ℕ):Fin (m+2):=0
def high90 (m:ℕ):Fin (m+2):=Fin.last (m+1)
def skipL90 (m:ℕ):Fin (m+1)↪Fin (m+2):=⟨Fin.succ,Fin.succ_injective _⟩
def skipH90 (m:ℕ):Fin (m+1)↪Fin (m+2):=⟨Fin.castSucc,Fin.castSucc_injective _⟩
def skip2_90 (m:ℕ):Fin m↪Fin (m+2):=⟨fun j=>j.castSucc.succ,
  (Fin.succ_injective _).comp (Fin.castSucc_injective _)⟩

theorem lines90 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q):
    let S:=combined a b
    let A:=line90 K (low90 m)
    let B:=line90 K (high90 m)
    J87 P d Q e K (m+2)≤finrank ℂ S ∧
    K + J87 P d Q e K (m+1)≤finrank ℂ ↥(S ⊔ A) ∧
    K + J87 P d Q e K (m+1)≤finrank ℂ ↥(S ⊔ B) ∧
    2*K + J87 P d Q e K m≤finrank ℂ ↥(S ⊔ (A ⊔ B)):=by
  intro S A B
  have lo:A≤LinearMap.ker (keep89 K (skipL90 m)):=remove90 _ _ _ (fun j=>Fin.succ_ne_zero _)
  have hi:B≤LinearMap.ker (keep89 K (skipH90 m)):=by
    apply remove90
    intro j eq
    have :=congrArg Fin.val eq
    simp [skipH90,high90] at this
    omega
  have both:A ⊔ B≤LinearMap.ker (keep89 K (skip2_90 m)):=by
    refine sup_le (remove90 K (low90 m) (skip2_90 m) (fun j=>Fin.succ_ne_zero j.castSucc)) ?_
    apply remove90
    intro j eq
    have :=congrArg Fin.val eq
    simp [skip2_90,high90] at this
    omega
  have ne:low90 m≠high90 m:=by simp [low90,high90,Fin.ext_iff]
  refine ⟨(h.kept hd he (.refl _)).trans (Submodule.finrank_map_le _ _),?_,?_,?_⟩
  · exact (Nat.add_le_add (line_dim90 K (low90 m)).symm.le
      (h.kept hd he (skipL90 m))).trans (add_ker90 S A _ lo)
  · exact (Nat.add_le_add (line_dim90 K (high90 m)).symm.le
      (h.kept hd he (skipH90 m))).trans (add_ker90 S B _ hi)
  exact (Nat.add_le_add (line_pair90 K ne).symm.le
    (h.kept hd he (skip2_90 m))).trans (add_ker90 S _ _ both)

#print axioms add_ker90
#print axioms lines90
end
end RectangularH3.U2Jan
