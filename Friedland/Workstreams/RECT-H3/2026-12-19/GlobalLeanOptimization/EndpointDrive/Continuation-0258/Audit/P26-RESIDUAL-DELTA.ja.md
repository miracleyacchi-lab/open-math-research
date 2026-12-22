# P26 の残存義務（02:58開始分）
P26上の旧被覆帰結は追加cut0。最後にP27で新cut1（最下段）、13葉全域閉鎖0。基準 ca13d604a01c59ba6138b5693e384975df3b8b98。P26 正準式・89個の祖先 Valid・Cap・旧証明原本を保持。
## 新しい全体の実還元
受理 `RectangularH3.Backwards107.official_p26_iff_all_rank_tops0258 : H3Exact ↔ P26AllRankTopInputs0258`。
```lean
def P26AllRankTopInputs0258 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ p26OrderedHits0258, ¬hit a b (smallRankHigh0225 a b r)) →
    GridSpan a b (smallRankHigh0225 a b r) r
```
真の右端でのみ Cap を自動化し、正確な89個の祖先Hit否定を要求する。下側点の同階数回収には既受理 rank_step_recovery_p26_0225 を使用。公式定理の証明ではなく等価な最終入力型である。strict3.652s/3430008KiB、audit2.774s/3388380KiB、K4.018s/3069640KiB、標準3公理。ソース Verified/Relink/P26GlobalRankTop0258.lean、object SHA 6ef47bc9f9430a25a80d0a6b037b28ef3cf2f628eefb50923a5eee23d4f66fd0。
全13葉で受理 `p26_deficit_remainder_pos0258 : Strict a b c → scopeAfterLowerOddBoundary0225 a b c → 0 < deficit a b c % L a b`。これは旧Matchingの実Cutから導く既除外の算術再表現。新cutではない。
## 13葉（旧ReducedLeafInputs0013の型は同ディレクトリに保存）
|葉|今回の実消費・残存|
|---|---|
|early|両奇t4の実純roster一般化。既PureNumericRosterに含まれる。c=L 下側両奇、c<L、低軸t4の補集合は全域未閉鎖。|
|smallDeficit|全89否定の右端型。E=floor(abL/(L+c))、L<E≤3b、E≠2L、上端飽和除外。a=4下端は旧Spare実geometry、a=5別。非飽和右端の実GridSpanが必要。|
|firstAxes|7≤a≤12。early/smallDeficitより外の幾何未閉鎖。|
|largeFirst|既HIGHER/Case3aを保持、条件外の実出口が必要。|
|smallWide|偶奇混合G9既cutを保持、予算外・t<6・G8/G2の真の実入力が残る。|
|smallLower|付録Sの実整数割当等が不足。|
|smallUpper34|共通実支持からの全域証明不足。|
|smallUpper35|同上、幅条件を混同しない。|
|outer|旧t≤4正短幅空性はearly側。L+5≤c の実高欠損配送が不足。|
|braid|satellite parking実幾何不足。|
|projective|4a≤b<400a の共通コア商の実接続不足。|
|centered|X.2同一rawの全受け手・全Hall・物理行列読戻し未完成。|
|upper47|117鍵の条件外を含む実配置・標数0輸送不足。|
全葉を終えたとは主張しない。元13葉の最終消費と rank-top 新同値の両方を保持し、到達グラフで実使用するものだけを選ぶ。
### 追加の受理
`RectangularH3.Backwards107.grid_odd_t4_max_low_axis0258 {a b c : ℕ} (ha:9≤a)(hab:a≤b)(hb:2*(a*a)-a<b)(hc:c=L a b+4)(hoa:a%2=1)(hob:b%2=1) : GridSpan a b c (expected a b c)`。実roster `odd_t4_max_low_axis_roster0258` を消費。既祖先 `pureNumericRosterHit1858` 型で表現できるため新cutではない。a=5,7 と幅条件より下は未消費。P26直接空性のimport試験は受理ではない（初回OOM、D variant provider欠落）。
`FirstAxis7914P26Live0258` は (7,9,14) の最新P26/Cap所属を実D26選択環境で strict/audit/K 合格。rank 32。真の c=L 下側両奇点（L=7+9−2=14）。XOR健全性・実F2入力のLean受理は別段階であり、外部882階数だけでGridSpanを主張しない。
`RectangularH3.Backwards107.p26_top_lower_clamped_actual_family0258` は P26の小欠損真右端で lo=b+1 なら a=5 ∧ 10≤b ∧ c=b+1 を受理（obj 9136684069c68e0c872369535bad1ea35e421b23fae7d75b830e0682316324e8）。a=4の旧Spare、b=5の旧556、b=6..9の旧Matchingを消費。b≥10全てがliveとの主張ではない。この残余の実幾何が必要。
`p26_small_deficit_field_iff_physical_inputs0258 : (∀ {a b c : Nat}, Strict a b c → p26Guard0225 a b c → deficit a b c≤3*b → Goal a b c) ↔ P26SmallDeficitPhysicalInputs0258` は D26 修正版でpaired（obj f0261cb18c8222a2a5129dd023c397f3c802376f04e0629225444fa1daa5c573）。元P26を消費した e=ab-r 添字の実幾何入力同値。Eの上下界、lo≤hi、89非Hitを保持。算術縮約であって全称GridSpanをまだ供給しない。初回OOMとD初回型の停止は別保存。
(7,9,14;32) 実非巡回 binary 証明書：先頭98行/882の `RectangularH3.Noncyclic79140258.rows_00` が strict5.717s/3076048KiB, audit2.350s/K7.760s/2760356KiB, 標準3で受理。全行とsoundness joinが必要。
D26構成を単一providerに修正した実消費 `early_four_p26_odd_low_bound0258 {a b c} (hs:Strict a b c) (ha:9≤a) (hc:c=L a b+4) (hoa:a%2=1) (hob:b%2=1) (hp:scopeAfterLowerOddBoundary0225 a b c) : b≤2*(a*a)-a` が最終paired。source 66023b9c91f0c331995b5449c670c0f362d9fb981d913c738313650e8944cc3e、obj58feceb46e38608f61e88a028765e7e2d8f12a4c78e9699a216bc66352d8de7a、strict2.820s/3430176KiB, audit2.569s/3389392KiB。既祖先からの実空性、cut増分0。元t4低軸a5,7および幅以下の枝は別。
`p26_matching_owner_budget_excluded0258 {a b c : ℕ} (hs : Strict a b c) (hp : scopeAfterLowerOddBoundary0225 a b c) : expected a b c < c*(deficit a b c ⌈/⌉ L a b)` も実P26へ消費しpaired。source 5a93ed0fbe6e953cbbaf46544b0480b5d33c0024c9744c1e5091888ee6632c00、obj9d5bbe1e9e76f8e1dc1f3d715b6b95236e0731ac3b8f2d5ce4bfb2b2073268bd、strict2.796s/3425736KiB audit2.195s/3385836。旧Matchingによる既除外の新しい厳密必要条件。公式cut増分0。
全9 shard 882/882行 paired、true tangent右逆・XOR健全性の実消費。無条件 `RectangularH3.Noncyclic79140258.grid_7914 : GridSpan 7 9 14 32` が受理（source 288487f9b0ce59df2821e65aba9a9fda4a1556b8541a907f7db3bc31e9ba8da7、obj7dd1067aff411a99c86cabff9586446770d904a92f4422c3cd8b6ab21dfe78ad、strict2.384s/2584256KiB、audit2.150s/2553168KiB、K4.168s/2258104KiB、標準3）。既P26 liveを消費できる実固定点。公式切断の成否は最終root結果を参照。

### 最終新規除外 P27
(7,9,14;32) singleton Valid c3188fbe5d7e87b4c7e6a97dd5adf0adeb4d8c071c306564cf9e3abbc85c13df を P26に実消費し公式同値・空選択fresh 同SHA66794bc9…まで受理。90祖先cut、early下側両奇の1点。P27の残存域はP26からこのHitを引いたものと新Cap。89-hit版の全域還元はP26型として保持。
