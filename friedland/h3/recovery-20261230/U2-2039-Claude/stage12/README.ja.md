# U2 第12段：証明経路の根本的再監査（Claude、2026-12-31）

起点：6158e810。

## 1. 最終目標と統合定理

- 公式の結合（JoinV1270／JoinV1306、`Unified269.official1275`）は `H3 ↔ secondPort1113 (after1267 S) ∧ finite1275` です。
  - `Unified269.second1270 : originalSecond ↔ secondPort1113 (after1267 S)`
  - U2 の固定目標は `secondPort1113 (after1267 S)` そのもので、これより短い経路はありません。
- `claudeU2Closed_of3` は `claudeU2Closed_of` から G1 を分けただけです。**G1 を独立した入力にする必要はありません。**
- **新しい接続（lean/ClaudeCentral88.lean、厳格コンパイル rc=0、leanchecker rc=0、公理3種）**
  ```lean
  def Central88 (a b c) := 5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b
  def Central88V24 : Prop := ∀ {a b c}, Strict a b c → Central88 a b c → GridSpan a b c (expected a b c)
  theorem central_of_88 : Central88V24 → CentralV24
  theorem r1332_of_central88 (h : Central88V24) :
      secondPort1113 (after1267 S) ↔ secondPort1113 (after1332 S)
  theorem claudeU2Closed_of88 (hC : Central88V24) (hRest : secondPort1113 (after1332 S)) :
      secondPort1113 (after1267 S)
  ```
  - `Central88` は第24版 定理8.8 の中央域（§8.56：b≥41、5 ≤ t = c−L ≤ L−6）を、文言どおり E の条件なしで書いたものです。
  - 第10段の `CentralBand`（高欠損だけ）より広い範囲ですが、Duet が形式化する第24版の主張そのものです。
  - a=9〜11 の中央域は、既存の帯ですでに空なので含めていません。

## 2. 実際の残余：何が本当に残るか（上界モデルによる判定）

除外条件として census に反映済みのものに加え、新たに個別に調べたものは次のとおりです。

- a=7 に構文上当てはまりうる base1030 のヒット 66 個のうち、高欠損形式に効きうるもの
  - `highAllNatGate0218`：移植して試算し、0 件でした。
  - `higherWideSqrtHit1828`：空でした（2b < E と 4E < 5L が両立しない）。
  - `higherStaticBudgetHit2018`：a=7 では実数不等式が成り立ちません。
- `acceptsV`・`accepts`・`acceptsT`（G1 で 542 件を除去）

| 範囲 | 上界の残余 | 区分 |
|---|---|---|
| a=5〜8、b≥41、L+5≤c≤2L−6 | 129,634（b<400） | **定理8.8 中央域（Duet）** |
| a=5〜11、b≥501（640 まで確認） | 中央域以外は **0** | 既存の帯で閉じている |
| a=7、§8.57（c≥2L−5）、b≤500 | 有限（400≤b≤500 で 563＋34） | 有限部分 |
| a=6、8〜11 の §8.57 | b<57 などの有限部分（4,920 の一部） | 有限部分 |
| b ≤ 40 | 8,656 | 有限（定理7.32（三）、付録） |
| a=12〜24 | b<120 のみ（120≤b<300 で 0） | 有限 |
| a ≥ 25 | 小さい b で上界に行が残る | 付録V の表（a=25〜30）、付録R の計画、`acceptsV` など未移植の層で除去されている可能性がある（未確定） |

**結論（上界モデル上）**：U2 の残余は、Duet の `Central88V24` を除くと有限です（主に b ≤ 500、a≥12 は小さい b）。無限族は中央域だけです。

## 3. 最短経路と残る証明義務

1. **Duet**：`Central88V24`（第24版 定理8.8 の中央域、a=5..8）。
2. **Claude**
   - (i) **大きい b の空集合補題**：b ≥ 501 なら `after1332 S` の形式は存在しない。スコープ内の既存補題（`outside1315`、`sevenLeft1315`、band1325 の各帯）から導けるはずです。これで `hRest` が有限の命題になります。
   - (ii) **有限部分**：既存の決定可能な判定（`WideV24.acceptsV` → `gridV`、`Wide1149.grid`、`Bank29.Accept89` → `apply89` など）を `decide` で使い、通らない形式だけを有限体証明書で閉じます。
3. `claudeU2Closed := claudeU2Closed_of88 hC hRest`

数千件の有限体証明書の新規生成は、(ii) で既存の判定を当てた後に、本当に残るものだけを対象にします。
