import PacketDuoPicker

/-! # Two complementary active donors, predecessor, and true free labels -/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d m a b c r : ℕ} {L : Layout a r} {g : Fin a}

/-- No analytic or matrix condition is part of the test. -/
structure Cut (b c r m t u n d : ℕ) : Prop where
  blocks : t+u+n=m
  firstSize : t+u=d+1
  secondSize : d<n
  balance : t≤u
  count : m≤b
  defect : m=b-m+d
  space : m+m+u+n≤c
  supply : m+m≤r
  early : u+d+1≤b-m
  late : d+t+2≤b-m
  room : (b-m)*(c-m-m) ≤ r-m-m+(u*(u-1)+n*d+(t*d+u*t))

theorem receive {o z : Fin m → Fin r} {j : Index t u n → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hz : ∀ i l, L.owner (z l) = L.owner (z i))
    (hf : ∀ i, L.dest (z i) = g)
    (h : Available L b c d g j) (hc : Cut b c r m t u n d) :
    Nonempty (Placement L b c g) := by
  obtain ⟨hm,hd,hn,ht,hp,hm',he,hr,h₁,h₂,hroom⟩ := hc
  have hu : 0 < u := by omega
  have h' : u ≤ n := by omega
  have he' : u+n ≤ c-m-m := by omega
  choose pick hpick using selector h hu hd
  have hprev (v l : Fin m) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hh := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hh
    exact hh
  refine overlay L g o z j hinj ho hprev (cost d) (slot ht h' he') pick ?_
    (fun v i => (hpick v i).2) (capacity ht h' he' h₁ h₂) (by omega) (by omega)
    (by omega) (by omega) hr ?_
  · intro v w hv i i' hpk
    apply separate ht h' he' hv
    exact (hpick v i).1.symm.trans ((congrArg side hpk).trans (hpick w i').1)
  rw [accounting]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.Duo
