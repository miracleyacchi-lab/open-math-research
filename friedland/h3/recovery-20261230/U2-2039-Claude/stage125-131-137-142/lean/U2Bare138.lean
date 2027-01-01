import U2Bare137
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {H:Nat}
variable {u:Plan} {Q:Nat→Nat}

theorem mass138 (hg:g<a) (hp:prev a g<a)
    (hi:u.i g<a) (hj:u.j g<a):
    r≤sumV (M a r u g) a+(count a r g+(count a r (prev a g)+(u.P g+u.Q g))):=by
  let take (i w:Nat):Nat→Nat:=fun t=>if t=i then w else 0
  have charge:=mono126 (u:=count a r) (n:=a)
    (v:=fun t=>M a r u g t + (take g (count a r g) t + (take (prev a g) (count a r (prev a g)) t +
      (take (u.i g) (u.P g) t + take (u.j g) (u.Q g) t))))
    (by
      intro t ht
      simp only [take,M,active]
      split <;> rename_i c
      · rcases c with c|c
        · rw [if_pos c,c];omega
        rw [if_pos c,c];omega
      split
      · omega
      split <;>omega)
  rw [total133 _ (by omega),split126,split126,split126,split126,
    show sumV (take g (count a r g)) a=count a r g from one126 _ hg,
    show sumV (take (prev a g) (count a r (prev a g))) a=count a r (prev a g) from one126 _ hp,
    show sumV (take (u.i g) (u.P g)) a=u.P g from one126 _ hi,
    show sumV (take (u.j g) (u.Q g)) a=u.Q g from one126 _ hj] at charge
  exact charge

def first138 (a g:Nat):Nat:=prev a (prev a g)
def second138 (a g:Nat):Nat:=prev a (first138 a g)
def move138 (a r:Nat) (Q:Nat→Nat):Plan:=
  ⟨first138 a,second138 a,fun g=>count a r (first138 a g)-Q (first138 a g),fun g=>Q (second138 a g)⟩

theorem idx138 (ha:5≤a) (hg:g<a):
    let i:=first138 a g
    let j:=second138 a g
    i<a ∧ j<a ∧ i≠g ∧ j≠g ∧ i≠j ∧ next a i≠g ∧ next a j≠g ∧
    prev a g<a ∧ dest134 a i=g:=by
  simp only [first138,second138,dest134,prev,next]
  repeat' first | omega | split

theorem once138 (f:Nat→Nat) (hi:i<a):
    sumV (fun t=>if t=i then f t else 0) a=f i:=by
  rw [←one126 (f i) hi]
  apply congr133
  intro k _
  split
  · rename_i e
    rw [e]
  rfl

theorem load138 (hi:i<a) (h:Q i≤count a r i):
    load a r (move138 a r Q) i=true:=by
  unfold load
  apply decide_eq_true
  let p:=fun t=>count a r t-Q t
  let cost (f:Nat→Nat) (t:Nat):Nat:=if t=i then f t else 0
  have ha:0<a:=by omega
  have fp (f:Nat→Nat):sumV (fun g=>cost f (first138 a g)) a=f i:=by
    unfold first138
    rw [prev133 (fun g=>cost f (prev a g)) ha,prev133 (cost f) ha]
    exact once138 f hi
  change sumV (fun g=>cost p (first138 a g)) a+sumV (fun g=>cost Q (second138 a g)) a≤_
  unfold second138
  change sumV (fun g=>cost p (first138 a g)) a+sumV (fun t=>cost Q (first138 a (prev a t))) a≤_
  rw [fp,prev133 (fun t=>cost Q (first138 a t)) ha,fp]
  unfold p
  omega
#print axioms mass138
#print axioms load138
end RectangularH3.U2Jan.Num120
