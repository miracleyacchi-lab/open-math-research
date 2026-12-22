import X2ShortNativeFloorDims0258
import X2PaperFloorRoster2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

private theorem sub_intersection_dim0534 (Mi Mj b : ℕ) (hi : Mi≤b) (hp : b≤Mj+Mi) :
    Mj-(Mj+Mi-b)=b-Mi := by omega

/-- Numeric data for the existing marked-short physical consumer, all
expressed in the actual integer owner counts and original remainder. -/
structure MarkedShortBudget0450
    (d r dj rj m Mi Mj Mg p pi K dNext dOut b : ℕ) : Prop where
  hr : r≤d
  hrj : rj≤dj
  hbud : 2*d-r≤p
  hgt : d<p
  hbudj : 2*dj-rj≤pi
  hgtj : dj<pi
  hCap : d+m≤Mi
  hSmall : d-r≤m
  hGap : Mi≤Mg+1
  hK : d+1≤K
  hW : d≤dNext
  hN : m≤dOut
  hNextDim : dNext=d+(b-Mi)
  hOutDim : dOut=m+(b-Mi)
  hPos : Mg<Mi→d-r<m
  hRoomj : dj+1≤K
  hKj : K≤Mj
  hSmallj : dj-rj≤Mj-K
  hDimj : Mj-dj=b-Mi

/-- Consume the original (74) simultaneously for the actual i,j labels,
rather than assuming the geometric consumer's rounded quantities. -/
theorem x2_actual_marked_short_budget0450 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (i j g : Fin a) (hGi : G i=g)
    (hjN : finRotate a j=i) (hjO : (G.trans (finRotate a)) j=g)
    (y : Fin a→ℕ) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let p:=fun u=>M u-q u-eps u
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤p u) → (∀u,0<rem u→2*d u-rem u≤p u) →
    MarkedShortBudget0450 (d i) (r i) (d j) (r j) (o i)
      (M i) (M j) (M g) (p i) (p j) (b-M g) (M (finRotate a i)) (M (out i)) b := by
  intro M d out o q rem eps r p hD hK0 hOut hBasic hMass
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  obtain ⟨_,_,_,_,hr,hbud,hgt,hSmall,hCap,hGap,hPos⟩ := x2_paper_floor_marked_inputs2159
    (y:=y i) ha i (G i) (hPair i (finRotate a i)) (hPair i (out i))
    (hD i) (hK0 i) (hOut i) (hBasic i) (hMass i)
  obtain ⟨_,_,_,_,hrj,hbudj,hgtj,hSmallj,_,_,_⟩ := x2_paper_floor_marked_inputs2159
    (y:=y j) ha j (G j) (hPair j (finRotate a j)) (hPair j (out j))
    (hD j) (hK0 j) (hOut j) (hBasic j) (hMass j)
  obtain ⟨hW,hN,hNextDim,hOutDim,hRoomj,hKj,hDj⟩ :=
    x2_short_native_floor_dims0258 ha G i j g hjN hjO hD hOut
  change M i≤M (G i)+1 at hGap
  rw [hGi] at hGap
  have hK : d i+1≤b-M g := by
    have h := hK0 i
    rw [hGi] at h
    omega
  have hPos' : M g<M i→d i-r i<o i := by
    intro h
    exact (hPos (by rwa [hGi])).1
  have hSj : d j-r j≤M j-(b-M g) := by
    change d j-r j≤M j+M (out j)-b at hSmallj
    have ho : out j=g := hjO
    rw [ho] at hSmallj
    have hk := hM g
    omega
  have hDimj : M j-d j=b-M i := by
    change d j=M j+M i-b at hDj
    rw [hDj]
    exact sub_intersection_dim0534 (M i) (M j) b (hM i) (hPair j i)
  exact ⟨hr,hrj,hbud,hgt,hbudj,hgtj,hCap,hSmall,hGap,hK,hW,hN,hNextDim,hOutDim,
    hPos',hRoomj,hKj,hSj,hDimj⟩
#print axioms x2_actual_marked_short_budget0450
end RectangularH3.X2
