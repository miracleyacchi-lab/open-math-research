import KitFlow57

/-! Explicit auxiliary columns. A marked label has zero primary
column and its unique actual auxiliary is received by the secondary
account. No independent column is chosen for an absent differential. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
variable {m n h c b l : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c) (e δ f γ : ℂ)
    (u U v V w W : Team c b) (M : Team h b) (N : Team n b) (D : Team m b)

def Acolumn : DataA q b c :=
  (join u U (fun i => if i∈q.S then 0 else M i),fun i => N i.val)
def Bcolumn : DataB q b c :=
  (join v V D,fun i => M i.val)
def Hcolumn : DataH m n b c :=
  (join w W (fun i => if i∈q.T then 0 else N i),0)

theorem pay_A
    (hR : ∀ r i,read (y.1 i) (u r)+q.tA i*read (y.1 i) (U r)=0)
    (hH : ∀ i,sample (Z.2.2 i) (y.2.2 i) u=0 ∧ sample (Z.2.2 i) (y.2.2 i) U=0)
    (hB : ∀ i,sample (sendB q ρ p Z (f*γ) i) (y.2.1 i) u=0 ∧
      sample (sendB q ρ p Z (f*γ) i) (y.2.1 i) U=0)
    (hA : ∀ i x,sample (Z.1 i) x u=0 ∧ sample (Z.1 i) x U=0)
    (hJ : ∀ i,i∉q.S → ∀ j,
      diff q.k (q.tH j) (q.tH i) * sample (Z.2.2 i) (y.2.2 j) u +
      e*((q.tH j+q.tH i)*sample (Z.2.2 i) (y.2.2 j) v)=read (y.2.2 j) (M i))
    (hK : ∀ i,i∈q.T → ∀ j,
      (q.tB j+q.tB i)*sample (sendB q ρ p Z (f*γ) i) (y.2.1 j) u +
      γ*(diff q.b (q.tB j) (q.tB i)*sample (Z.2.1 i) (y.2.1 j) w)=read (y.2.1 j) (N i)) :
    aBill q ρ p y Z (f*γ) (Acolumn q u U M N) +
      e • xAB q y Z (Bcolumn q v V M D) + γ • xAH q y Z (Hcolumn q w W N)=0 := by
  have hu : part0 (Acolumn q u U M N).1=u := rfl
  have hU : part1 (Acolumn q u U M N).1=U := rfl
  have hv : part0 (Bcolumn q v V M D).1=v := rfl
  have hw : part0 (Hcolumn q w W N).1=w := rfl
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩
    · simpa [aBill,lawMap,primary,xAB,xAH,takingH,coord_eval,Acolumn,join] using hR r i
    · simpa [aBill,lawMap,primary,xAB,xAH,takingH,row0_eval,hu] using (hH i).1
    · simpa [aBill,lawMap,primary,xAB,xAH,takingH,row1_eval,hU] using (hH i).2
    by_cases hi : i∈q.S
    · simp [aBill,lawMap,primary,xAB,xAH,takingH,coord_eval,muted,Acolumn,join,hi,read]
    have hpart : part0 (join u U (fun i => if i∈q.S then 0 else M i))=u := rfl
    simp [aBill,lawMap,primary,xAB,xAH,takingH,coord_eval,row0_eval,hv,muted,
      Acolumn,hi,join,hpart]
    linear_combination hJ i hi j
  · funext i
    apply Prod.ext
    · simpa [aBill,lawMap,xAB,xAH,row0_eval,hu] using (hB i).1
    simpa [aBill,lawMap,xAB,xAH,row1_eval,hU] using (hB i).2
  · funext ⟨i,j⟩
    have hn : (Acolumn q u U M N).2 i=N i.val := rfl
    simp [aBill,lawMap,xAB,xAH,givingB,row0_eval,hu,hw,rd_apply,hn,pulses]
    linear_combination hK i.val i.property j
  funext ⟨i,x⟩
  apply Prod.ext
  · simpa [aBill,lawMap,xAB,xAH,row0_eval,hu] using (hA i x).1
  simpa [aBill,lawMap,xAB,xAH,row1_eval,hU] using (hA i x).2

theorem pay_B
    (hR : ∀ r i,read (y.2.1 i) (v r)+q.tB i*read (y.2.1 i) (V r)=0)
    (hA : ∀ i,sample (Z.1 i) (y.1 i) v=0 ∧ sample (Z.1 i) (y.1 i) V=0)
    (hH : ∀ i,sample (sendH q p Z (e*δ) i) (y.2.2 i) v=0 ∧
      sample (sendH q p Z (e*δ) i) (y.2.2 i) V=0)
    (hB : ∀ i x,sample (sendB q ρ p Z (f*γ) i) x v=0 ∧
      sample (sendB q ρ p Z (f*γ) i) x V=0)
    (hD : ∀ i j,diff q.a (q.tA j) (q.tA i)*sample (Z.1 i) (y.1 j) v=read (y.1 j) (D i))
    (hJ : ∀ i,i∈q.S → ∀ j,
      (q.tH j+q.tH i)*sample (sendH q p Z (e*δ) i) (y.2.2 j) v +
      δ*(diff q.k (q.tH j) (q.tH i)*sample (Z.2.2 i) (y.2.2 j) u)=read (y.2.2 j) (M i)) :
    bBill q ρ p y Z (e*δ) (f*γ) (Bcolumn q v V M D) + δ • xBA q y Z (Acolumn q u U M N)=0 := by
  have hu : part0 (Acolumn q u U M N).1=u := rfl
  have hv : part0 (Bcolumn q v V M D).1=v := rfl
  have hV : part1 (Bcolumn q v V M D).1=V := rfl
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have h : primary q.tB (cuts q.tA q.a) y.1 y.2.1 Z.1 (Bcolumn q v V M D).1=0 :=
      (primary_eq _ _ _ _ _ _).mpr ⟨hR,fun i => (hA i).1,fun i => (hA i).2,hD⟩
    simpa [bBill,lawMap,xBA] using h
  · funext i
    apply Prod.ext
    · simpa [bBill,lawMap,xBA,row0_eval,hv] using (hH i).1
    simpa [bBill,lawMap,xBA,row1_eval,hV] using (hH i).2
  · funext ⟨i,j⟩
    have hm : (Bcolumn q v V M D).2 i=M i.val := rfl
    simp [bBill,lawMap,xBA,givingH,row0_eval,hv,hu,rd_apply,hm,pulses]
    linear_combination hJ i.val i.property j
  funext ⟨i,x⟩
  apply Prod.ext
  · simpa [bBill,lawMap,xBA,row0_eval,hv] using (hB i x).1
  simpa [bBill,lawMap,xBA,row1_eval,hV] using (hB i x).2

theorem pay_H
    (hR : ∀ r i,read (y.2.2 i) (w r)+q.tH i*read (y.2.2 i) (W r)=0)
    (hB : ∀ i,sample (Z.2.1 i) (y.2.1 i) w=0 ∧ sample (Z.2.1 i) (y.2.1 i) W=0)
    (hA : ∀ i,sample (Z.1 i) (y.1 i) w=0 ∧ sample (Z.1 i) (y.1 i) W=0)
    (hH : ∀ i x,sample (sendH q p Z (e*δ) i) x w=0 ∧
      sample (sendH q p Z (e*δ) i) x W=0)
    (hJ : ∀ i,i∉q.T → ∀ j,
      diff q.b (q.tB j) (q.tB i) * sample (Z.2.1 i) (y.2.1 j) w +
      f*((q.tB j+q.tB i)*sample (Z.2.1 i) (y.2.1 j) u)=read (y.2.1 j) (N i)) :
    hBill q p y Z (e*δ) (Hcolumn q w W N) + f • xHA q y Z (Acolumn q u U M N)=0 := by
  have hu : part0 (Acolumn q u U M N).1=u := rfl
  have hw : part0 (Hcolumn q w W N).1=w := rfl
  have hW : part1 (Hcolumn q w W N).1=W := rfl
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩
    · simpa [hBill,lawMap,primary,xHA,takingB,coord_eval,Hcolumn,join] using hR r i
    · simpa [hBill,lawMap,primary,xHA,takingB,row0_eval,hw] using (hB i).1
    · simpa [hBill,lawMap,primary,xHA,takingB,row1_eval,hW] using (hB i).2
    by_cases hi : i∈q.T
    · simp [hBill,lawMap,primary,xHA,takingB,coord_eval,muted,Hcolumn,join,hi,read]
    have hpart : part0 (join w W (fun i => if i∈q.T then 0 else N i))=w := rfl
    simp [hBill,lawMap,primary,xHA,takingB,coord_eval,row0_eval,hu,muted,Hcolumn,hi,join,hpart]
    linear_combination hJ i hi j
  · funext i
    apply Prod.ext
    · simpa [hBill,lawMap,xHA,row0_eval,hw] using (hA i).1
    simpa [hBill,lawMap,xHA,row1_eval,hW] using (hA i).2
  · funext a
    exact False.elim (Finset.notMem_empty a.1.val a.1.property)
  funext ⟨i,x⟩
  apply Prod.ext
  · simpa [hBill,lawMap,xHA,row0_eval,hw] using (hH i x).1
  simpa [hBill,lawMap,xHA,row1_eval,hW] using (hH i x).2

#print axioms pay_A
#print axioms pay_B
#print axioms pay_H
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
