import EchoForestA26J2Q38Rows39

/-! Finite entrance, second part. All values and the first eight
proofs are imported from the same namespace. The cap and the packed
product are still required; neither is accepted as an assumption. -/
namespace RectangularH3.Wide29.Forest39.Raster.A26J2Q38Chain

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem bound_6 : run 6 (fun i => run 98 (fun u => A i u≤600000))=true :=
  by decide +kernel
theorem bound_12 : run 12 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=6) 6 rfl bound_6 (by decide +kernel)
theorem bound_18 : run 18 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=12) 6 rfl bound_12 (by decide +kernel)
theorem bound_24 : run 24 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=18) 6 rfl bound_18 (by decide +kernel)
theorem bound_30 : run 30 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=24) 6 rfl bound_24 (by decide +kernel)
theorem bound_36 : run 36 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=30) 6 rfl bound_30 (by decide +kernel)
theorem bound_42 : run 42 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=36) 6 rfl bound_36 (by decide +kernel)
theorem bound_48 : run 48 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=42) 6 rfl bound_42 (by decide +kernel)
theorem bound_54 : run 54 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=48) 6 rfl bound_48 (by decide +kernel)
theorem bound_60 : run 60 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=54) 6 rfl bound_54 (by decide +kernel)
theorem bound_66 : run 66 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=60) 6 rfl bound_60 (by decide +kernel)
theorem bound_72 : run 72 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=66) 6 rfl bound_66 (by decide +kernel)
theorem bound_78 : run 78 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=72) 6 rfl bound_72 (by decide +kernel)
theorem bound_84 : run 84 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=78) 6 rfl bound_78 (by decide +kernel)
theorem bound_90 : run 90 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=84) 6 rfl bound_84 (by decide +kernel)
theorem bound_96 : run 96 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=90) 6 rfl bound_90 (by decide +kernel)
theorem bound : run 98 (fun i => run 98 (fun u => A i u≤600000))=true :=
  Bundle.extend (a:=96) 2 rfl bound_96 (by decide +kernel)

private theorem bound17 (x u : Nat) : nth 17 x u ≤ 131072 :=
  Nat.le_of_lt (Nat.mod_lt (x >>> (17*u)) (by decide : 0 < ((1:Nat) <<< 17)))

theorem low : run 98 (fun i => run 98 (fun u => V i u≤131072))=true := by
  apply Bundle.all_true
  intro i _
  apply Bundle.all_true
  intro u _
  exact bound17 _ u

theorem small : Bundle.cap 98 8796093022208 600000 131072 blocks V :=
  ⟨by decide,bound,low⟩
theorem products_6 : run 6 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  by decide +kernel
theorem products_12 : run 12 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=6) 6 rfl products_6 (by decide +kernel)
theorem products_18 : run 18 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=12) 6 rfl products_12 (by decide +kernel)
theorem products_24 : run 24 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=18) 6 rfl products_18 (by decide +kernel)
theorem products_30 : run 30 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=24) 6 rfl products_24 (by decide +kernel)
theorem products_36 : run 36 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=30) 6 rfl products_30 (by decide +kernel)
theorem products_42 : run 42 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=36) 6 rfl products_36 (by decide +kernel)
theorem products_48 : run 48 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=42) 6 rfl products_42 (by decide +kernel)
theorem products_54 : run 54 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=48) 6 rfl products_48 (by decide +kernel)
theorem products_60 : run 60 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=54) 6 rfl products_54 (by decide +kernel)
theorem products_66 : run 66 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=60) 6 rfl products_60 (by decide +kernel)
theorem products_72 : run 72 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=66) 6 rfl products_66 (by decide +kernel)
theorem products_78 : run 78 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=72) 6 rfl products_72 (by decide +kernel)
theorem products_84 : run 84 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=78) 6 rfl products_78 (by decide +kernel)
theorem products_90 : run 90 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=84) 6 rfl products_84 (by decide +kernel)
theorem products_96 : run 96 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=90) 6 rfl products_90 (by decide +kernel)
theorem products : run 98 (fun i => Bundle.product 65537 98 8796093022208 blocks V i)=true :=
  Bundle.extend (a:=96) 2 rfl products_96 (by decide +kernel)
theorem a₉ : run 98 (fun i => inverse 65537 98 A V i)=true :=
  Bundle.checked small products

theorem checked : Ticket 65537 64 B D T L A V := ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩

#print axioms checked
end RectangularH3.Wide29.Forest39.Raster.A26J2Q38Chain
