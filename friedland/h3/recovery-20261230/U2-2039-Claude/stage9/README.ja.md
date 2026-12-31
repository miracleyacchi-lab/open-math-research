# U2 第9段（Claude、2026-12-31）

起点：2abbb8a2（r1329）。完全閉鎖には至っていません。以下は、閉鎖に向けた接続部品と、正確な不足箇所の確定です。

## 1. Duet との接続定理（依頼5）— ClaudeCentralPort.lean

- 厳格コンパイル rc=0、leanchecker rc=0（7秒）、公理は3種のみです。

```lean
def RectangularH3.ClaudeU2.CentralBand (a b c : ℕ) : Prop :=
  5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b ∧
    L a b + b ≤ deficit a b c ∧ deficit a b c ≤ 3 * b
def RectangularH3.ClaudeU2.CentralV24 : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → CentralBand a b c → GridSpan a b c (expected a b c)
def RectangularH3.ClaudeU2.after1330 (S : Scope) : Scope := rest1160 CentralBand (after1329 S)
theorem RectangularH3.ClaudeU2.r1330_of_central (h : CentralV24) :
    secondPort1113 (after1267 S) ↔ secondPort1113 (after1330 S)
```

- `CentralBand` は、第24版 定理8.8 の中央域（5 ≤ t = c−L ≤ L−6、b ≥ 41）を U2 の高欠損域 a=5..8 に限ったものです。§8.58〜8.69 と付録U.2〜U.4 が対応します。
- Duet が `CentralV24` を証明すれば、仮定を外した r1330 がその場で得られます。
- 原稿は既に見つかっている Friedland-V24.tex（sha256 786e66283a4e…）を使います。行番号は stage8/DUET_HANDOVER.ja.md にあります。

## 2. V24Central の5件の定義不一致（依頼4）

- **最終命題への影響：ありません。**
  - `secondPort1113` からも `after1328` からも、不一致の5定義には到達しません（lean/Dep.lean で、メモ化した依存探索により確認）。
  - したがって `claudeU2Closed` の型はこの5定義に依存しません。
- **証明への影響：49件**（NG3〜NG217、XG33。r1329 の bandAuto2 の一部）が依存します。ただし内容の差はありません。
  - 全 olean の版を比較しました（lean/Cmp.lean、tables/cmp_v24central.txt）。
  - 結合環境の版（env65 の V24Labels/V24RealRows）と U4 の版（Flow738 など）の違いは次の3点だけです。
    - 衛生名（`_hyg` の番号）
    - 補助マッチャの名前（`Piece.main.match_1` と `Piece.row.match_1`）
    - 補助証明の名前（`incoming._proof_1` / `sendTo._proof_1` と `Packet738._proof_1`）
  - 正規化すると5件とも一致します。補助証明は命題の証明なので、証明無関係性により定義的に等しくなります。
  - さらに、移送時の addDeclCore(doCheck=true) で、依存する定理はすべて結合環境側の定義のもとでカーネル検査を通っています。
- **結論**：同値証明も名前空間の分離も必要ありません。

## 3. §8.57 と定理7.32（依頼2）

### 既存の Lean 定理と残余の関係

| 第24版 | Lean | 範囲 | 残余との関係 |
|---|---|---|---|
| 定理7.12（二）、系7.17 a=8 | `SmallV89.grid712`（pDirect1189、SmallWUpper） | 8≤a≤11、b≥198、4L≤3E≤9b（a=8 は 3E≤ab） | スコープ連鎖に反映済み |
| §7.37〜7.40（89） | `SmallV89.upper` | 8≤a≤11、b≥111、2L≤E≤3b、3E≤ab | 反映済み |
| 同上、b≥57 版 | **`ClaudeUpper.upper`（新規、small 系統、rc=0）** | 8≤a≤11、b≥57、2L≤E≤3b、3E≤ab、a=8→E+4<3b | 残余に該当なし（既存の band1325 で除去済み）。一般補題として dot と共有 |
| 定理7.18 中央部 | `SmallV89.middle718`、`mid`、`low` | 8≤a≤11、b≥111、L≤3d、4d≤5L | 反映済み |
| §8.72（89）、§7.23 | `SmallV89.grid89` | a≥7、b≥57、Bank29.Feasible a b E j（j=4,5）と3つの積不等式 | a=7 は pay7Z（2b+16 ≤ E）として反映済み |
| 定理7.32（四） | `Low37Grid`／`third_original_full_783_hit0031`／`valid_third_exact_donor0031` | a≥7、(at−1)(2a−4+t) < 2b | base1030 の `scopeAfterThirdExactDonor0031` で除去済み |

### 本当に残る部分（正確な範囲）

- **G1：a=7 の細い族。** §8.57、定理7.18 の a=7 分岐。
  - 範囲：2b−4 ≤ E ≤ 2b+15（b ≥ 25000 ではスコープの rem7Z の一部に一致し、無限族です）。
  - 既存の `grid89` が使えない理由：`Bank29.Feasible 7 b E 4` で、d=3 のとき `j²+need ≤ after(H)` が (E+4) mod b ≥ 約20 を要求します。そのため E < 2b+16 では成り立ちません。
  - 第24版の処理：§8.57 の表（a=7：k=5, s=6、E/B ∈ (2, 5/2]）で、§7.39 の指定可能性 T ≥ 98 を用います。
  - 必要な Lean 化は、**s=6 行で 5 点を指定する Feasible の a=7 版**です（分類4）。
- **G2：a=8..11 で b ∈ [41,56]、a=8 で b ≤ 89 のうち E+4 ≥ 3b または 3E > ab のもの。** 有限です。第24版は付録U.1・U.4 の消去計算で処理しています。
- **G3：b ≤ 40（定理7.32（三））。** 有限です。
- **中央域：** Duet が担当します（§1）。

## 4. U4・U5・U6・FC の再利用（依頼6）

- U4（Broad331、Belt310、Packets134、Upper.Ridge.*）と U5（fifthGrid など）の GridSpan 定理は、どれも E > 3b 側か a ≥ 12/19 の範囲でした。
- U2 の残余（E ≤ 3b）に直接使える新しい定理はありませんでした。
- FC の `Upper.Ridge.FC.paid985` は、スコープの `thin` に反映済みです。

## 5. 次の最短経路

1. G1：`Bank29.Feasible` の s=6 版を Lean 化し、`grid89` と同じ形で a=7 の細い族を閉じます（Claude）。
2. G2・G3：有限の形式ごとの証明書です。ClaudeGaleFrame.group と、付録U の消去入力を使います（Claude）。
3. 中央域：`CentralV24`（Duet）→ r1330_of_central。
4. 1〜3 の帯をすべて portRest で除き、残る述語が空であることを示して `claudeU2Closed` を得ます。
