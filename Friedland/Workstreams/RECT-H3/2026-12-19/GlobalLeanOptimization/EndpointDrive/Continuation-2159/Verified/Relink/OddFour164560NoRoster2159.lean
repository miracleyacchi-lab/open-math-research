import PureNumericRoster1858
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem odd_four_164560_no_roster_2159 : ¬ Nonempty (PureNumericRoster1858 16 45 60 364) := by
  classical
  rintro ⟨p⟩
  let w (i : Fin 16) := p.w (p.d i)
  let M := p.M
  let s := finRotate 16
  have hR : (∑ i,M i)=364 := p.hR
  have hrot : (∑ i : Fin 16,M (s i))=364 :=
    (Fintype.sum_equiv s _ _ (fun _=>rfl)).trans hR
  have hp (i : Fin 16) : M i+M (s i)=45+w i := by
    have hh : 45≤M i+M (s i) := by
      simpa only [M,s,Equiv.symm_apply_apply,Nat.add_comm] using p.full (s i)
    have hw : w i=M i+M (s i)-45 := p.weights i
    omega
  have hW : (∑ i,w i)=8 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hp i)
    simp only [Finset.sum_add_distrib,hR,hrot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    omega
  have hclass (j : Fin p.k) :
      (∑ u : Fin (p.n j), w (p.cls j u).val) ≤ ∑ i, w i := by
    calc
      _ = ∑ i : {i : Fin 16 // p.d i=j}, w i.val :=
        Fintype.sum_equiv (p.cls j) _ _ (fun _=>rfl)
      _ ≤ _ := by
        rw [← Finset.subtype_univ (fun i : Fin 16 => p.d i=j),Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
        exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
  have hwidth (j : Fin p.k) : p.w j≤2 := by
    have hb := hclass j
    have hc : (∑ u : Fin (p.n j),w (p.cls j u).val)=p.n j*p.w j := by
      calc
        _ = ∑ _u : Fin (p.n j),p.w j := by
          apply Finset.sum_congr rfl
          intro u _
          change p.w (p.d (p.cls j u).val)=p.w j
          rw [(p.cls j u).property]
        _ = _ := by simp
    rw [hc,hW] at hb
    have hn := p.hn j
    by_contra! hbad
    have ht := Nat.mul_le_mul hn (show 3≤p.w j by omega)
    omega
  have hsq (i : Fin 16) : (w i:ℤ)*((M i:ℤ)-M (s i))=
      (M i:ℤ)^2-(M (s i):ℤ)^2 - 45*((M i:ℤ)-M (s i)) := by
    have hz : (M i:ℤ)+M (s i)=45+(w i:ℤ) := by exact_mod_cast hp i
    have hh := congrArg (fun q:ℤ => q*((M i:ℤ)-M (s i))) hz
    nlinarith only [hh]
  have hWeighted : (∑ i, (w i*M i)) = ∑ i, (w i*M (s i)) := by
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hsq i)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
    have hr : (∑ i : Fin 16, (M (s i):ℤ)^2)=∑ i : Fin 16, (M i:ℤ)^2 :=
      Fintype.sum_equiv s _ _ (fun _=>rfl)
    have hr' : (∑ i : Fin 16, (M (s i):ℤ))=∑ i : Fin 16, (M i:ℤ) :=
      Fintype.sum_equiv s _ _ (fun _=>rfl)
    rw [hr,hr'] at hs
    have hz0 : (∑ i, (w i:ℤ)*(M i:ℤ)) - (∑ i, (w i:ℤ)*(M (s i):ℤ))=0 := by linarith only [hs]
    have hz : ((∑ i, (w i*M i) : ℕ):ℤ)=((∑ i, (w i*M (s i)) : ℕ):ℤ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using sub_eq_zero.mp hz0
    exact_mod_cast hz
  let B := ∑ i,w i*M i
  let V (g : Fin 16) := ∑ j,p.w j*p.Q j g
  have hTotal : (∑ g,V g)=B := by
    unfold V B
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, p.w j * ∑ g,p.Q j g := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ u : Fin (p.n j), w (p.cls j u).val*M (p.cls j u).val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← p.balance j,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        change p.w j*M (p.cls j u).val=p.w (p.d (p.cls j u).val)*M (p.cls j u).val
        rw [(p.cls j u).property]
      _ = ∑ j, ∑ i : {i : Fin 16 // p.d i=j}, w i.val*M i.val := by
        apply Finset.sum_congr rfl
        intro j _
        exact Fintype.sum_equiv (p.cls j) _ _ (fun _=>rfl)
      _ = _ := Fintype.sum_fiberwise p.d (fun i => w i*M i)
  have hEq : 2*B=360+∑ i,w i*w i := by
    have he (i : Fin 16) : w i*(M i+M (s i))=45*w i+w i*w i := by rw [hp]; ring
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>he i)
    simp only [Nat.mul_add,Finset.sum_add_distrib,← Finset.mul_sum,hW,←hWeighted] at hs
    dsimp [B]
    omega
  have hBupper : B≤188 := by
    have hw (i : Fin 16) : w i*w i≤2*w i := Nat.mul_le_mul_right _ (hwidth (p.d i))
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hw i)
    rw [← Finset.mul_sum,hW] at hs
    omega
  have hone (j : Fin p.k) : p.w j≤1 := by
    by_contra! hj
    have he : p.w j=2 := by have := hwidth j; omega
    have hw (g : Fin 16) : 20≤V g := by
      have hv := p.hminQ j g
      rw [he] at hv
      have hs := Finset.single_le_sum (f:=fun k => p.w k*p.Q k g) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      change p.w j*p.Q j g≤V g at hs
      rw [he] at hs
      omega
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun g _=>hw g)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hTotal] at hs
    omega
  have hbin (i : Fin 16) : w i=0 ∨ w i=1 := by
    have hw := hone (p.d i)
    change w i≤1 at hw
    omega
  have h184 : B=184 := by
    have he (i : Fin 16) : w i*w i=w i := by rcases hbin i with h|h <;> simp [h]
    simp_rw [he] at hEq
    rw [hW] at hEq
    omega
  obtain ⟨j1,hj1⟩ : ∃ j,p.w j=1 := by
    by_contra! hn
    have hw (i : Fin 16) : w i=0 := by
      rcases hbin i with h|h
      · exact h
      · exact (hn (p.d i) h).elim
    simp [hw] at hW
  let S (g : Fin 16) := w (s.symm g)
  have hS : (∑ g,S g)=8 := by
    unfold S
    exact (Fintype.sum_equiv s.symm _ _ (fun _=>rfl)).trans hW
  have hSM : (∑ g,S g*M g)=184 := by
    calc
      _ = ∑ i,w i*M (s i) :=
        (Fintype.sum_equiv s _ _ (fun i => by simp [S])).symm
      _ = B := hWeighted.symm
      _ = 184 := h184
  have hsPair (g : Fin 16) : M g+M (s.symm g)=45+S g := by
    simpa [S,add_comm] using hp (s.symm g)
  let F (g : Fin 16) : ℤ := 356*(1-(S g:ℤ)) - 15*((M g:ℤ)-(S g*M g:ℕ)) + 6*S g
  have hv (g : Fin 16) : F g ≤ (V g:ℤ) := by
    rcases hbin (s.symm g) with hz|ho
    · change S g=0 at hz
      have hp0 := hsPair g
      rw [hz,add_zero] at hp0
      have hm : M g≤45 := p.bm g
      have hx := p.hX g
      change (((45-M g)*(60-(M g+M (s.symm g))):ℕ):ℤ) -
        ((((∑ i,M i)-M g-M (s.symm g)):ℕ):ℤ) ≤ (V g:ℤ) at hx
      rw [hR,hp0,show (364-M g-M (s.symm g))=319 by omega] at hx
      simp only [F,hz,Nat.cast_zero,zero_mul,sub_zero]
      simp only [show 60-45=15 by decide,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_ofNat] at hx
      linarith
    · change S g=1 at ho
      have hq := p.hminQ j1 g
      rw [hj1] at hq
      have hh := Finset.single_le_sum (f:=fun k => p.w k*p.Q k g) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j1)
      change p.w j1*p.Q j1 g≤V g at hh
      rw [hj1,one_mul] at hh
      have hv' : 6≤V g := by omega
      simpa [F,ho] using (show (6:ℤ)≤(V g:ℤ) by exact_mod_cast hv')
  have hd := Finset.sum_le_sum (s:=Finset.univ) (fun g _=>hv g)
  have hsZ : (∑ g : Fin 16,(S g:ℤ))=8 := by exact_mod_cast hS
  have hmZ : (∑ g : Fin 16,(M g:ℤ))=364 := by exact_mod_cast hR
  have hsmZ : (∑ g : Fin 16,((S g*M g:ℕ):ℤ))=184 := by exact_mod_cast hSM
  have hvZ : (∑ g : Fin 16,(V g:ℤ))=184 := by exact_mod_cast hTotal.trans h184
  simp only [F,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsZ,hmZ,hsmZ,hvZ] at hd
  norm_num at hd

#print axioms odd_four_164560_no_roster_2159
end RectangularH3.EarlyTransport46
