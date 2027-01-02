import U2Delivered78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

theorem slow_of_keep (x:Fin (site (instanceTable a b t) z i.val).P) (l:Fin (site (instanceTable a b t) z i.val).d)
    (ok:(Sum.inr (x,l):Main (site (instanceTable a b t) z i.val).P (site (instanceTable a b t) z i.val).d)∉(site (instanceTable a b t) z i.val).omitAt h) :
    fast (instanceTable a b t) z i (Fin.castLE hp x) l=false := by
  apply decide_eq_false
  rintro ⟨low,h0⟩
  have le:(site (instanceTable a b t) z i.val).p≤x.val:=low
  have lx:=x.isLt
  unfold Site.P at lx
  have flag:=h.flag
  have e:(site (instanceTable a b t) z i.val).e=1:=by omega
  have eq:x=⟨(site (instanceTable a b t) z i.val).p,by unfold Site.P;omega⟩:=Fin.ext (by simp;omega)
  rw [eq,truncation h e] at ok
  exact h0 ⟨e,congrArg Fin.val eq,Nat.lt_of_not_le ok⟩

abbrev gathered := coreRows h (D.localData u Y E W v i h hp) (py Y E i) (pz E i Z)

theorem main_rows (adr:Addresses u E i hp) (j:↥((site (instanceTable a b t) z i.val).omitAt h)ᶜ) :
    let R:=D.rebase u Y
    includeAt (instanceTable a b t) z i (gathered D u R Z E W v i h hp (.inl j)) ∈ firstSpan D u R Z E W v := by
  let R:=D.rebase u Y
  rcases j with ⟨x|⟨x,l⟩,mem⟩
  · exact ordinary_mem D u R Z E W v i (.inl x)
  have s:=slow_of_keep i h hp x l (Finset.mem_compl.mp mem)
  have q:=arrived_A D u R Z E W v i (Fin.castLE hp x) l s
  unfold dropAt at q
  rw [←adr.1 x] at q
  let A:=Repeat.Fill.Shared.adapt (replaceY (D.localData u R E W v i h hp) (py R E i)) (pz E i Z)
  change includeAt (instanceTable a b t) z i (famCols (site (instanceTable a b t) z i.val).hp A.M.s A.M.v A.M.y A.M.z A.M.w (.inr (x,l)))∈firstSpan D u R Z E W v
  rw [D.main_col u Y E W v i hp adr h Z x l]
  exact q

#print axioms main_rows
end Global78
end
end RectangularH3.U2Jan.High77
