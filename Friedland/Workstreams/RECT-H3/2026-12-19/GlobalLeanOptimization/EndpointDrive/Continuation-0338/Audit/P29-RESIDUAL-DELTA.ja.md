# P29（92祖先）真のrank-top残存
P29AllRankTopInputs0338 = OrderedRankTopInputs0338 p29OrderedHits0338。p29OrderedHits0338 := p27OrderedHits0338 ++ [cyclicShiftNativeHit0338] ++ [activePermutationHit0338]（Lean定義はp28を経由）。長さ92、foldl afterHit full=P29を実証明。正確なrank-top型：
∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
 smallRankLow0225 a b r≤smallRankHigh0225 a b r →
 (∀ hit ∈ p29OrderedHits0338, ¬hit a b (smallRankHigh0225 a b r)) →
 GridSpan a b (smallRankHigh0225 a b r) r
真の右端のみCap自動。90/91/92 cutの同値・rank回収を保持。真の右端で13分類を使う。元13葉式はREDUCED-LEAF-TYPES.lean。
|葉|実入口/追加幾何/不足|
|---|---|
|early|両奇t4 active permutationの局所無条件領域・P29実cut、非巡回3slab共通構成候補。c=L両奇下側全域,c<L,t4補集合は未閉鎖。|
|smallDeficit|a5下端族の実偶奇rank, a4旧Spare, Eの倍数/Matching既除外。block-star共通開・層合成の物理入力未供給。真右端非飽和のgeometry必要。|
|firstAxes|7≤a≤12、a7 even c=b+10 m≥41の無条件実新一般族、P28の実cut。その他幅/高さが残る。|
|largeFirst|旧HIGHER/Case3aの実Valid条件外が残る、active/cyclicの実数値条件で新cut。|
|smallWide|G9偶奇混合条件の旧除外を維持。t<6/予算外/G8/G2が不足、active/cyclic新条件の実消費。|
|smallLower|付録S整数割当と実geometry、P29 Hit以外。|
|smallUpper34|共通支持・実接続が不足。|
|smallUpper35|同上、幅条件の違い維持。|
|outer|旧正短幅はearly側。late高欠損遠側配送にP29の新一般gateを使える場合は除外済み、その他条件外。|
|braid|satellite parking, P29条件外。|
|projective|4a≤b<400a、共通コア商条件不足、P29条件外。|
|centered|実 floor/owner budget の十分域、marked-j物理J/stripe, 同一raw実local seeds、mixed hInv等を追加。全Hall物理条件と同一rawの共通非零、Rado出口が未完。|
|upper47|117鍵の条件外を含む実配置・標数0輸送。|
13全葉閉鎖は0、右端限定全域被覆完了0。新規一般cut2は実nonempty witness付き。全域H3Exact未証明。新Hitで全域の条件が変わるので、旧残点数や外部候補サンプルは最新残存数ではない。
追加の実数値必要条件：`permutation_native_slot_budget0338` 任意のρの合法slotから 3r+a≤2ab、`cyclic_native_slot_budget0338` と `active_native_slot_budget0338` に実消費。 `not_active_shift_of_small_deficit0338` : 9≤a → expected≤ab → deficit≤3b → ¬activePermutationHit0338。したがってこの範囲の小欠損へ新active cutを勝手に拡張しない。BAND91のr134では上の必要条件が破綻しActive/Cyclic両Hit否定。最新Scope+Capへの実接続はband側実受理を参照。
最終：Band91LiveP280338 と Band91LiveP290338 の実最新Scope+Capがともにpaired。BAND91はP29でもlive、追加の物理証明計算は不要。E完結→最新root同SHA→BAND公式cut+93列更新へ。
