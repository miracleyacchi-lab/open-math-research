# U2 第13段：最小の中央入力と、b ≥ 501・a = 5,6,7 の残余消滅（Claude、2026-12-31）

起点：43bb412c。

## 1. Duet への入力は最小の `CentralMinV24` で足りる

```lean
def CentralMin (a b c) := 5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L+5 ≤ c ∧ c+6 ≤ 2L ∧ E ≤ 3b ∧
    (L+b ≤ E ∨ (a = 5 ∧ 4b+8 < 5d))
def CentralMinV24 : Prop := ∀ {a b c}, Strict a b c → CentralMin a b c → GridSpan a b c (expected a b c)
theorem centralMin_of_88 : Central88V24 → CentralMinV24   -- 定理8.8 の中央域からも得られる
```

- 上界モデルでは、残余のうち中央域に入る 129,634 形式がすべて `CentralMin` に入ります（検算済み）。
- 第10段の `CentralBand`（L+b ≤ E のみ）では a=5 の 2,818 形式（4b+8 < 5d < 5b）が漏れます。
- 第12段の `Central88` は不要に広すぎます。
- Duet の現在の364定理（退化の代数化・補間・一般階数・補題8.5 の下界など）は Mathlib 上のライブラリで、まだ GridSpan には接続していません。したがって入力は、範囲が最小の `CentralMinV24` を推奨します。

## 2. b ≥ 501・a = 5,6,7 の残余消滅（Lean で証明、数値の一般化ではない）

```lean
theorem RectangularH3.ClaudeU2.large567 (st : Strict a b c) (hP : after1329 S a b c)
    (hc : c = smallRankHigh0225 a b (expected a b c)) (hE : deficit a b c ≤ 3*b)
    (hL : L a b + 5 ≤ c) (ha : 5 ≤ a ∧ a ≤ 7) (hb : 501 ≤ b) : CentralMin a b c
```

- 厳格コンパイル rc=0、leanchecker rc=0、公理は3種のみです。
- 証明に使ったもの
  - スコープの tail1075 から得る E < d²（`sq_of_S`）
  - 既存の `Reduction980.outside1315`（after1315 から、a=5：2b<3d+30、a=6：21(b+4)<20d、a=7：4(b+5)≤3d）
  - band5 の否定
  - 右端の値と `ApplyZ.volume`（r+E=ab、c·E ≤ r·L）
- これらから、c+6 ≤ 2L、L+b ≤ E（a=6,7）、4b+8 < 5d（a=5）を `nlinarith` で導きます。

## 3. 統合定理（最小入力版）

```lean
def after1333 (T) := rest1160 CentralMin (after1329 T)
def RestObligation : Prop := -- after1333 S の port。ただし (5≤a≤7 ∧ 501≤b) を除く
theorem claudeU2Closed_ofMin (hC : CentralMinV24) (hR : RestObligation) :
    secondPort1113 (after1267 S)
```

- a=5,6,7、b ≥ 501 の形式は `large567` によって `CentralMin` に入ります。after1333 はそれを除いているので空です。

## 4. 残る義務 `RestObligation`

- **a=8、b ≥ 501**：band1325 の否定から L/3 ≤ d ≤ 5L/4 は除かれます。残るのは次の2つです（上界モデルでの内訳は records/prof8.py）。
  - d < L/3（第24版 定理7.12（一）の領域）。E<d²、range1030、shortWidth1034、region1086、bandModel、usableZ、ready1241（Corr715）の和集合で除かれます。
  - 8b < 3E ≤ 8b+15 の境界帯。usableZ（pay8Z）か割り切りで除かれます。
- **a ≥ 9、b ≥ 501**：上の a=8 と同じ型の被覆に加えて、a ≥ 12 では paid1127・keep1117 などが必要です。
- **b ≤ 500 の有限部分**と **a ≥ 25**：未確定です。
