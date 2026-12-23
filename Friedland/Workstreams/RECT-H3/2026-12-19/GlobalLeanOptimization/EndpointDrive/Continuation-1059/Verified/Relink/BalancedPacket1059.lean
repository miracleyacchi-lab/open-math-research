import ThirdConsecutivePackets102

namespace RectangularH3.EarlyTransport46

def BalancedPacketKey1059 (M P : Nat) :=
  Fin (M % (M / P)) ⊕ Fin (M / P - M % (M / P))

def balancedPacketSize1059 (M P : Nat) : BalancedPacketKey1059 M P → Nat
  | .inl _ => M / (M/P) + 1
  | .inr _ => M / (M/P)

def balancedPacketStart1059 (M P : Nat) : BalancedPacketKey1059 M P → Nat
  | .inl k => k.val * (M/(M/P)+1)
  | .inr k => M%(M/P)*(M/(M/P)+1) + k.val*(M/(M/P))

theorem balanced_packet_bound1059 {M P e : Nat} (hP : 0<P) (hM : P≤M)
    (he : M≤(M/P)*e) (k : BalancedPacketKey1059 M P) :
    P ≤ balancedPacketSize1059 M P k ∧
    balancedPacketSize1059 M P k ≤ e := by
  have hq : 0<M/P := (Nat.div_pos hM hP)
  have hbase : P ≤ M/(M/P) := (Nat.le_div_iff_mul_le hq).2 (by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _)
  have hcap : M/(M/P) ≤ e := Nat.div_le_of_le_mul (by
    simpa only [Nat.mul_comm] using he)
  have hdiv := Nat.div_add_mod M (M/P)
  cases k with
  | inl i =>
    have hi : 0<M%(M/P) := Nat.zero_lt_of_lt i.isLt
    have hlt : M/(M/P)<e := by
      by_contra h
      have hh : M/(M/P)=e := by omega
      rw [hh] at hdiv
      omega
    simp only [balancedPacketSize1059]
    omega
  | inr i => exact ⟨hbase,hcap⟩

theorem balanced_packet_sizes1059 {M P : Nat} (hP : 0<P) (hM : P≤M)
    (k : BalancedPacketKey1059 M P) :
    P ≤ balancedPacketSize1059 M P k ∧
    balancedPacketSize1059 M P k ≤ 2*P-1 := by
  have hq : 1≤M/P := Nat.div_pos hM hP
  have hr := Nat.mod_lt M hP
  have hdiv := Nat.div_add_mod M P
  have he : M≤(M/P)*(2*P-1) := by
    have hpos : P-1≤(M/P)*(P-1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (P-1) hq
    have hsplit : 2*P-1=P+(P-1) := by omega
    rw [hsplit,Nat.mul_add]
    rw [Nat.mul_comm P (M/P)] at hdiv
    omega
  exact balanced_packet_bound1059 hP hM he k

private theorem balanced_packet_total1059 {M P : Nat} (hP : 0<P) (hM : P≤M) :
    M%(M/P)*(M/(M/P)+1) + (M/P-M%(M/P))*(M/(M/P)) = M := by
  have hq : 0<M/P := Nat.div_pos hM hP
  have hr := Nat.mod_lt M hq
  have hf : M%(M/P)+(M/P-M%(M/P))=M/P := by omega
  have hh := congrArg (fun n => n*(M/(M/P))) hf
  simp only [Nat.add_mul] at hh
  rw [Nat.mul_add,Nat.mul_one]
  have hd := Nat.div_add_mod M (M/P)
  omega

def balancedPacketPositions1059 {M P : Nat} (hP : 0<P) (hM : P≤M) :
    (Σ k : BalancedPacketKey1059 M P, Fin (balancedPacketSize1059 M P k)) ≃ Fin M :=
  (Equiv.sumSigmaDistrib (fun k : BalancedPacketKey1059 M P => Fin (balancedPacketSize1059 M P k))).trans
    ((Equiv.sumCongr
      ((Equiv.sigmaEquivProd (Fin (M%(M/P))) (Fin (M/(M/P)+1))).trans finProdFinEquiv)
      ((Equiv.sigmaEquivProd (Fin (M/P-M%(M/P))) (Fin (M/(M/P)))).trans finProdFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (balanced_packet_total1059 hP hM))))

theorem balanced_packet_position_val1059 {M P : Nat} (hP : 0<P) (hM : P≤M)
    (k : BalancedPacketKey1059 M P) (i : Fin (balancedPacketSize1059 M P k)) :
    (balancedPacketPositions1059 hP hM ⟨k,i⟩).val = balancedPacketStart1059 M P k + i.val := by
  cases k with
  | inl k =>
    change i.val + (M/(M/P)+1)*k.val = k.val*(M/(M/P)+1)+i.val
    rw [Nat.mul_comm (M/(M/P)+1),Nat.add_comm]
  | inr k =>
    change M%(M/P)*(M/(M/P)+1)+(i.val+(M/(M/P))*k.val) =
      (M%(M/P)*(M/(M/P)+1)+k.val*(M/(M/P)))+i.val
    rw [Nat.mul_comm (M/(M/P))]
    omega

#print axioms balanced_packet_bound1059
#print axioms balanced_packet_sizes1059
#print axioms balanced_packet_position_val1059
end RectangularH3.EarlyTransport46
