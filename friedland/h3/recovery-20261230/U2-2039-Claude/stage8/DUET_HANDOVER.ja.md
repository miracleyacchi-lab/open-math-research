# Duet への引き渡し：U2 の高欠損残余（missingHigh）と第24版第8章の対応

作成：Claude（U2 担当）、2026-12-31。起点 debc6a2c（r1328）。
目的：Duet が担当する第8章中央域の新規実装と、Claude の既存定理による縮約が重ならないよう、境界を確定することです。

## 1. Lean 側の未解決命題（正確な型）

```lean
RectangularH3.Reduction980.secondPort1113 (RectangularH3.ClaudeU2.after1328 S)
-- S = RectangularH3.U2Sector40.trim1112 (RectangularH3.Reduction980.tail1098
--       RectangularH3.U2Sector40.bounds1086 RectangularH3.U2Sector40.region1086
--       RectangularH3.U2Sector40.further1094)
```

`secondPort1113 X` は `RootPortSecond198 X` で、次を要求します。

```
∀ a b c, Strict a b c → ScopeRankTopGuard0711 X a b c → deficit ≤ 3b → L+5 ≤ c →
  （12個の否定ヒット）→ CurrentP71.hard a b c (expected a b c) → GridSpan a b c (expected a b c)
```

Duet に渡す補題の型は次のとおりです。Claude 側の残余は、この補題を差し込める形にしてあります。`portRest` で除去帯として加えれば、そのまま r13xx の同値が得られます。

```lean
theorem missingHigh {a b c : ℕ} (st : RectangularH3.Strict a b c)
    (ha : a ≤ 8)
    (hE : RectangularH3.deficit a b c ≤ 3 * b)
    (hd : RectangularH3.L a b + b ≤ RectangularH3.deficit a b c)
    (hc : c = RectangularH3.Backwards107.smallRankHigh0225 a b (RectangularH3.expected a b c))
    (hL : RectangularH3.L a b + 5 ≤ c)
    (hard : RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c)) :
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

hc（右端条件）と hard は外しても構いません。外せば補題はより一般になります。

## 2. 第24版での該当箇所（原稿 Friedland-V24.tex、sha256 786e66283a4e…、13,670行）

- **定理8.8**（4910行目、`th148`、第8章補遺二「第一辺が5から11までの場合」、4908〜5268行目）
  - 主張：5 ≤ a ≤ 11 の全許容形式で S_R が成り立つ。
  - §8.56：c ≤ L と c = M は定理8.1、b ≤ 40 または t = c−L ≤ 4 は定理7.32 の範囲。残りは b ≥ 41 で次の二つ。
    - c ≥ 2L−5：§8.57（定理7.18、系7.17、定理7.12、§7.39、補題7.28、§7.68〜7.69、付録U.1・U.4）
    - 5 ≤ t ≤ L−6：中央域、§8.58〜8.69
  - 中央域の内訳：
    - 補題8.9（5010行目）
    - 補題8.10（5021行目、§8.60「同じ第二部分空間を繰り返す補間」）
    - 補題8.11（5079行目、§8.63「一方の行き先の点数が少ないとき」、§8.49 の (74)(76) を使用）
    - b ≥ 2001 は §8.65〜8.69
    - 41 ≤ b ≤ 2000 は付録U.2〜U.4（10987〜11092行目）。消去の入力は U.5〜U.7
  - §8.70（5264行目）で結論。

## 3. 実際の残余と第24版の区分の対応（上界モデル、b<400 (a≤11)）

上界モデルに反映したもの（tables/residual_by_a.csv）：

- 第5段の census の全フィルタ
- r1327 と r1328 の除去帯
  - paid 天然幅判定
  - a≥12 の second-leaf 定理
  - ClaudeChart
- 12個の否定ヒットのうち計算可能な6個（half, even, odd, unit, partial, freePeriod）。どれも 1 件も除去しませんでした。残り6個のうち3個は、条件 d+1 ≤ b のため高欠損域では空になります。
- usableStrongZ（pay5Z〜pay8Z、middleZ）。EightZ.margin は未移植なので、保守的に除去しない扱いです。
- wide1161、ready1241（Corr715）、paid1127
- hard（3つの pencil gate の6通りの置換と、E%a、E%b）

| a | 高欠損 d≥b | うち §8.57 (c≥2L−5) | うち 中央域 付録U.2〜U.4 | うち 定理7.32 (b≤40 または t≤4) |
|---|---|---|---|---|
| 5 | 27,689 | 0 | 27,570 | 119 |
| 6 | 55,992 | 0 | 55,624 | 368 |
| 7 | 36,871 | 2,868 | 33,518 | 485 |
| 8 | 11,133 | 528 | 10,104 | 501 |
| 9〜11 | 2,568 | 1,186 | 0 | 1,382 |

（数字は上界です。base1030 の内部連鎖、つまり約120層の afterHit スコープは未移植です。そのため実際の残りはこれ以下です。）

## 4. 分担の提案（重複回避）

- **Duet**：中央域 5 ≤ t ≤ L−6、a=5..8（§8.58〜8.69、付録U.2〜U.4）。高欠損残余のほぼ全部です。
  - b ≥ 25000 の無限族は、スコープの leftStrongZ（rem5Z〜rem8Z）と last1267 で次のように特徴づけられます。いずれもこの中央域に含まれます。
    - a=5：`b+3 < 4d ∧ (b ≤ d+3 ∨ …)`
    - a=7：`2b ≤ E+4 ∧ …`
- **Claude**：Duet の範囲と重ならない部分を既存定理で縮約します。
  - §8.57（c ≥ 2L−5）の a=7..11
  - 定理7.32 の範囲（b ≤ 40 または t ≤ 4）
  - 中域・低域の有限残り
  - 第7段の AutoGen による吸収の拡張（定数を含む結論にも対応する AutoGen2、489件）

## 5. 第24版原稿の所在（再確認の結果）

- 原稿本体：ローカルの同一ファイル6部（sha256 786e66283a4e で一致）。
  - src_in/Friedland-V24.tex
  - u2/unpacked/source/V24.tex
  - u2/p1241/source/V24.tex
  - r117/base339/V24.tex
  - gh/H3_V24_Proof38/PaperPackage38/references/Friedland-V24.tex
  - u2/pDirect1146/numeric/prev/papers/V24.tex
  - ZIP では fa/kit/Friedland-V24-Source.zip と H3_V24_Proof38.zip に入っています。
- GitHub：全20ブランチを検索しました。
  - V24 の名前を含むファイルは 2,026 件です（h3rec 40、plan 367、rec29 45、rec30 103、x-research 1,445 など）。
  - 原稿本体の .tex はブランチ上で見つかりませんでした。あるのは Lean 化の成果、対応表、抜粋 tex（V24-6112-6119.tex、upper_V24.tex など）です。
  - 第8章を参照する文書：
    - plan の Continuation-0113/Audit/V24-X2-CORE.ja.md（§8.49〜8.51）
    - rec29・rec30 の U4/*（§8.112〜8.114、U4 側）
- 第6段で「ソース欠如」としたのは §6.110 の Lean ソース（owner47/actual47 など）についてです。原稿の本文はここに挙げたとおり手元にあります。
