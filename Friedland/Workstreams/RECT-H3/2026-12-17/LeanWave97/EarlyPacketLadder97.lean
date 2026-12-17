import PacketPlain
import PaperPivotPartition85
import Mathlib.Order.Fin.Basic

/-! SECOND_GAP §1: all d earliest derivative rows at every evaluation
in a literal packet, by selecting its actual complementary kernel pivot. -/
namespace RectangularH3.Packet
open Matrix RectangularH3.Paper
noncomputable section

def packetPick97 {p D : Nat} (hp : D ≤ p) (i : Fin (p+1)) : Fin D ↪ Fin (p+1) :=
  (Fin.castLEEmb hp).trans ⟨i.succAbove, Fin.succAbove_right_injective⟩

theorem packetPick_earlier97 {p D : Nat} (hp : D ≤ p) (i : Fin (p+1)) (t : Fin D)
    (k : Fin (p+1)) (hk : k ≠ i) (hle : k ≤ packetPick97 hp i t) :
    ∃ z, packetPick97 hp i z = k := by
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hk
  have h : v ≤ (Fin.castLEEmb hp) t := Fin.succAbove_le_succAbove_iff.mp hle
  have h' : v.val < D := lt_of_le_of_lt h t.isLt
  exact ⟨⟨v.val,h'⟩,rfl⟩

@[instance_reducible] noncomputable def pivotFintype97 {m D : Nat} (pick : Fin D ↪ Fin m) :
    Fintype (pivotRest85 pick) := by
  classical
  exact (inferInstance : Fintype {t : Fin m // t ∉ Set.range pick})

theorem packet_pivot_equiv97 {m k D : Nat} (h : k+D=m) (pick : Fin D ↪ Fin m) :
    ∃ e : Fin k ⊕ Fin D ≃ Fin m, ∀ t, outPart e t = pick t := by
  classical
  let F := pivotRest85 pick
  let _ : Fintype F := pivotFintype97 pick
  let e := pivotPartition85 pick
  have hc : Fintype.card F = k := by
    have hsize := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hsize
    change D + Fintype.card F = m at hsize
    omega
  let f : Fin k ≃ F := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨(Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) f).trans e),
    fun t => pivotPartition_left85 pick t⟩

/-- Apply the actual kernel assignment and row-limit theorem to every
selected coordinate. The selection is constructed, rather than assumed. -/
theorem packet_plain_all97 {a b c m r s D p : Nat}
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → Nat) (E : ListOf r a) (hh : Function.Injective h)
    (j : Fin m ↪ Fin r) (u : Fin s → Fin r)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (hsum : b-s+D=m)
    (cat : Fin (p+1) ↪ Fin m) (hp : D ≤ p)
    (howner : ∀ l i, x (j l) = x (j (cat i)))
    (hfull : ∀ l i, f (j l) = f (j (cat i)))
    (hu : ∀ l i, x (u l) = f (j (cat i)))
    (hcluster : ∀ i k, d (j (cat i)) = d (j (cat k)))
    (hsame : ∀ l i, d (j l) = d (j (cat i)) → l ∈ Set.range cat)
    (horder : StrictMono (fun i => h (j (cat i)))) :
    ∀ i t, output y z h E (j (cat i)) (j (cat (packetPick97 hp i t))) ∈
      coreSpace x y z f d h E := by
  intro i t
  let pick := (packetPick97 hp i).trans cat
  obtain ⟨e,he⟩ := packet_pivot_equiv97 hsum pick
  have hne : j (outPart e t) ≠ j (cat i) := by
    rw [he]
    exact (j.injective.comp cat.injective).ne (Fin.succAbove_ne i _)
  have hd : d (j (outPart e t)) = d (j (cat i)) := by
    rw [he]
    exact hcluster _ _
  have hsel (l : Fin m) (hn : j l ≠ j (cat i)) (hd' : d (j l) = d (j (cat i)))
      (hl : h (j l) ≤ h (j (outPart e t))) : ∃ t', outPart e t' = l := by
    obtain ⟨k,rfl⟩ := hsame l i hd'
    have hk : k ≠ i := fun h => hn (congrArg (fun l => j (cat l)) h)
    rw [he] at hl
    have hk' : k ≤ packetPick97 hp i t := horder.le_iff_le.mp hl
    obtain ⟨v,hv⟩ := packetPick_earlier97 hp i t k hk hk'
    exact ⟨v,(he v).trans (congrArg cat hv)⟩
  have hp' := plain_core x y z f d h E hh (j (cat i)) j u (fun l => howner l i)
    (fun l => hfull l i) (fun l => hu l i) F hq hm e t hne hd hsel
  rwa [he] at hp'

#print axioms packet_plain_all97
end
end RectangularH3.Packet
