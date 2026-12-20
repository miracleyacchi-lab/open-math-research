# OUTER near5–8: Instant への実装引継ぎ
固定目的（RectangularH3）:
```lean
theorem outer_near5_8_grid {a b c t : ℕ}
    (hs : Strict a b c) (ha₁ : 25 ≤ a) (ha₂ : a ≤ 47)
    (hb : 400*a ≤ b) (htc : c=L a b+t) (ht₁ : 5≤t) (ht₂ : t≤8) :
    GridSpan a b c (expected a b c)
```
丸め・格子・量化順は変更しない。全送り先 h+1、部分送り先 h+3。受信 g の全送り h=g−1、部分送り h=g−3。その部分ドナーの全送り先 f=g−2 は別 owner。i+2 helper の代用は不可。

## 検証済み依存
namespace `RectangularH3.PaperOuter44.Receiver`。正確な全 binder は添付 src の theorem signature を参照（型や定義を削除する必要なし）。
- OuterNearPhysicalRows (PacketCharges + PacketRecipe): near_four_owner_full_row および near_four_owner_partial_row。後者は Σw_j·y(src_j)+Σu_j·y(fullOwner_j)=0 から +3 での真正 divided-difference が同じ transfer に属する。fullOwner は h+1。
- OuterNearCollisionBudget: `near_collision_budget {M K d : ℕ} (hM : 5000≤M) (hK : M≤K+6) (hd : d≤6) : let s := (M+23)/24; (d+1)*s+d≤M ∧ (d+1)*s≤K`。
- OuterNearCollisionMinor + OuterNearSlopeChoice: `near_collision_minor_with_actual_slopes (t : I → ℂ) (c : W → ℂ) (ht : Function.Injective t) (hc : ∀ w, c w≠0) (a d : L → ℂ) (h : ∀ i j, i≠j → a i≠a j ∨ d i≠d j) : ∃ ε : ℂ, ε≠0 ∧ Function.Injective (fun i => a i+d i*ε) ∧ (collisionMinor t c ε).det≠0`。
- OuterNearCollisionReadback imports PhysicalRows and CollisionMinor. `collision_physical_mem` 真行、`collision_readback_eq` 選択 Q 上で実 selected row matrix=collisionMinor、`collision_readback_no_left` はその選択行列の左関係なし。
- OuterNearPhysicalProbe (CollisionReadback), OuterNearCollisionOwnerFrame (CollisionMinor + OuterActualKernelFrame), OuterNearCollisionAssembly (その両方): `collision_actual_selected_onto` は `A0=nearPairRows ownerY ownerZ`、各行で `Q(ownerY o)=0 ∨ T(ownerZ o)=0`、`D-u*A1=nearPairRows (collisionPhysical ...) ...`、選択第三座標 `T(z_i)=1` と明列 probe/正規化 slope 条件、collision determinant≠0 から
```lean
(∀ w, Matrix.vecMul w ((D-u*A1)*ownerKernelFrame A0)=0 → w=0) ∧
∀ y₀, ∃ x, A0.mulVec x=0 ∧ (D-u*A1).mulVec x=y₀
```
を得る。同一点で (D−uA1)P の real-frame test を行う。この定理は選択一組条件付きで、全 receiver の rank を仮定も主張もしない。
- OuterNearCollisionSites (Assembly): budget→disjoint labels の `near_sites_from_budget`。同じ raw y を coordinate arrays にして `literal_probe_selected`, `literal_probe_anchor`, `literal_band_charge`。
- OuterNearStandingBands (Sites): `standing_bands_independent (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b) (i : I) : LinearIndependent ℂ (standingBand e B)` および `literal_full_owner_charge`（ラベル付き standing rowへ −1、他は0）。
- OuterNearOwnerBasis の新定理 `literal_full_owner_independent` は source 前方座標と互いに素な complement embedding の actual coordinate axes で standing bands を補い一緒に独立にする。未検証なら上記と分ける。

## 次の実装のみ
1. 四所有者 bit-word の全実ラベルを配置し、各 receiver の A0 を U_g⊗C standing rows と補 middle⊗Z₀（Z₀=own/full-incoming third spans）で構成。+3 donor h による lower の pivotSum は f=h+1 の standing rows のみで消すため、実係数 u について u*A1=0。この行選択・補正恒等式を同じ raw family で証明（hD を新しい仮定のままにしない）。
2. 唯一の partial donor を高々24の第三軸グループに分け、Sites/StandingBands/SlopeChoice の実数を供給。各 group の witness から共通 chart 上の非零多項式へ転送。証人を別々に選んだまま結合しない。
3. 独立な実サブセットを取った後、受信 g の残りは ordinary exterior only。P_g|U_j の全射な同じ chart の上で普通 decomposable rows を順に追加し、予算 K_gℓ≤R−M_g−M_{g−1}+M_h d_h を使って full rank。全 g の共通 open を poly minor で絞り、既存 transfer と grid_of_complex。ここは未検証。
一般O1、LOWDEFICIT、丸めの再検査、公式提出は今回しない。
