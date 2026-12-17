# 長方形 H3：局所分岐と有限付録の照合メモ

**基準**：`406860f29b06ae98dba887dbedf753496ea0803d` の
`Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/{PROOF,DEPENDENCIES}.md`。
下記の相対パスは `Friedland/Workstreams/RECT-H3/` から。各ピンの原稿本文を読んで、
統合原稿がその命題の範囲内で呼んでいるかをチェックした。**引用先の全幾何学を
ここで独立に証明したという意味ではない。** 厳密域
`4≤a≤b<c<(a−1)(b−1)`、`L=a+b−2`、`R=⌈abc/(L+c)⌉`、
`E=ab−R` を通用させる。以下の差 `d=c−L` と標準層番号
`j` は異なる。公式命題に上端等号・一般ランク下界は不要。

## A. 早い分岐を一か所に固定

| 入力条件 | 固定原稿と使用箇所 | 誤読を防ぐ条件 |
|---|---|---|
| `c<L` | `1143b1e84bb5064a036af022f064d35b68c583e2`, `2026-12-16/complete-short-axis-and-unbounded-ratio-three/PROOF.md`「Short third axis: complete」 | `a=4..10` G59、`11..13` G60、`14..62` SHORT_PACKET + SMALL_Y + TWO_EXCESS、`63..580` SHORT_63_PLUS、`≥581` G63/large-short。c=L は含まない。G59 の **幅 b の一定剰余区間**での持上げは、後述の **c の一定 R 区間**での射影で代用不可。 |
| `c=L` | 統合ピン `406860f…` の `2026-12-15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md` §§冒頭、2D/3D groups、Simultaneous final evaluation | `R=⌈ab/2⌉`。片方偶数は sliced matching case 2（断面寸法≥2K、予算等号）。両奇数は同一実点族の同時開集合と独立代表。別扱い `(5,5,8),(7,7,12)` は元の接行列の GF(1009) 証人。 |
| `c=L+1` | `86a6ee8426471beec4089b22aa4eda229bd8e4aa` `2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md` §§1–5 | 4–6 行は既存、残りに full-pivot overflow と整数割当。最後の3例は実接行列、一般結論の代用ではない。 |
| `c=L+2` | `6ca201c9358e479bda99f089e3dc1501e9db60e8` `2026-12-16/second-gap-and-donor-packing-limits/SECOND_GAP.md` | §1の純ラダーは一般 gap の補題、**全幅の結論は第2 gapだけ**。旧 `E≤2b` の SECOND/ WIDTHFREE_SECOND と別。 |
| `c=L+3` | `141001c10a68f0a6627a01fb447b7a6a893048dd` `2026-12-16/balanced-hessian-and-third-gap/THIRD_GAP.md` §§1–4 | 実パケット/剰余木+解析域+有限補集合。THIRD の `E≤3b` と別。この紙面引用は Lean で全第三 gap が閉じたという意味ではない。 |
| `c=L+4` | `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9` `2026-12-16/eleven-hundred-and-fourth-gap/FOURTH_GAP.md` | THIRD_GAP §§1–2 の一般パケット補題だけを輸入し、第三 gap の数値結論から射影しない。 |
| `a≥8,E≤3b` | `86a6ee8426471beec4089b22aa4eda229bd8e4aa` 同ディレクトリ `THIRD.md` §§1–4 | `a=8,b≥78` POLES、残り8行は BAND、`a≥9,b≥65` HIGHER。有限帯は `9≤a≤b≤64,c>L,2b<E≤3b`。**a=7 には呼ばない。** 後続原稿が引用する THIRD §1–3 の局所十分条件を、THIRD の有限数値範囲そのものと混同しない。 |

Early を先に取り除けば残りは整数差 `d≥5`。さらに THIRD を適用できる行では
`E>3b`。この順序なら、後の小幅・中間幅の有限付録に early や欠損低域を重ねない。
短軸や対角の別証明を小幅の有限計算で置換する必要はない。

## B. 第一軸 4–12 の局所分岐

| 軸 | 原稿と厳密な幅境界 | 実接空間／有限部の区別 |
|---|---|---|
| 4 | `58927f725f961e631b70391e5c009c50cb93fe14` の `2026-12-15/four-row-interpolation-and-period-extension/EVEN_FOUR.md` §§1–3（偶数 R）、`2026-12-15/omitted-label-and-gale-displacement/odd-four.md` §§1–4（奇数 R）。`c=b+1` は `R=2b`、`c=b+2=L` は上の対角証明。奇数高側は二つの容量が足りる通常配置と不足 `δ>0` の paired stratum。 | 容量だけで済まさず、零次で恒等的に消える真正行の一次差分、商の実現、および両方向を同じ既約族で満たすことが必要。 |
| 5 | `72f08c7bb48c600aeeb26a8b768d110bcc00f6b8` `2026-12-16/five-rows-and-third-width/PROOF.md` item 1、同 `FIVE.md`。短・対角は別、`b≤40` は `460ee160…/core-seam-and-repeated-eigenslot/PROOF.md`、`E≤2b` 又は `b≥2600` は `1936ed53…/full-second-width-and-small-axis-closure/PROOF.md`。残り `41≤b≤2599,c>L,E>2b`。 | MIX と REP の十分条件、丸めを含む整数選択及び **29** 個の一定 R 区間終端の実モジュラー証人。 |
| 6 | `770ee67351d44ac9d36489d8f7579c205863e9e1` `2026-12-16/six-row-closure/PROOF.md` 1–5、SIX_GATES、GAP。早い枝は `c≤L`、`b≤30`、`E≤2b+1`。残りの `c≥2b` は `0≤c−2b≤4`、`31..4319` の十分ゲートと `≥4320` の整数中心構成。 `L<c<2b,b≥2600` では `d=b−330` に端を含む両側の接続。 `31≤b≤2599,L<c<2b` は別の有限範囲。 | 最後の有限範囲の残差45例は `d≤20` の全幅 GAP、残55例は GAP の97例リストに含まれることを独立リスト照合する。97例を残55例と同一視しない。 |
| 7,8 | `b505b83240697dd4a9fd9153709471ad18f56122` `2026-12-16/seven-eight-closure/PROOF.md` items 1–3。先に `c≤L`、`E≤2b`。残り `b≤77` は BAND、`78..599` は SEVEN_EIGHT §5/EXTRA、`≥600` は SEVEN_EIGHT §§1–3,`1≤d≤3b/4`、その上は §5 の重なり (7行 FIVECORE、8行 POLES)。 | BAND は9,054実証人が11,410形式をカバー。3つの生の大行列は規約突合せのみ。中幅の36追加は七行の正確な残差。 |
| 9,10 | `5c58829710602c07debca018ee104c7769434c83` `2026-12-16/nine-ten-and-core-fans/PROOF.md` item 1。`b≤64` narrow、`b≥65` FLANK9/FLANK10 と short/diagonal/THIRD、下部と継ぎ目の既存結果。 | 二軸合計1,127の終端証人。大幅への外挿ではない。十行は fresh radial projection が既存の移動ファイバーを保存する条件を落とさない。 |
| 11 | `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9` `2026-12-16/eleven-hundred-and-fourth-gap/ELEVEN.md` §§1–3。先に `c≤L+2,E≤3b`。上側 `b≥70,c≥2L−5` は §2、下側 `b≥600,L+3≤c≤2L−6` は NINE_TWENTYFOUR + SEAM_9_24。残り `b=11..69` は全 c 残差、`b=70..599` は下側のみ。 | **b=65..69 の上側を広幅定理に渡さない**。固定18順序付き補助系は任意幅 core の証明、狭幅912終端は BAND 実証人、中幅7形式は個別ラダー（数値予算だけではない）。 |
| 12 | `1660eff1a996e3ec08a68beabc19a621409667b0` `2026-12-16/twelve-sixtyfive-and-seam-atlas/TWELVE.md` §§1–3。先に `d≤4,E≤3b`。上側 `b≥62,c≥2L−5` は FOUR_SLOTS、下側で `b≥600` は NINE_TWENTYFOUR+SEAM、`65..599` は NEAR12。残り `12≤b≤64,c≥L+5,E>3b,(b≤61 または c≤2L−6)`。 | FOUR_SLOTS は一つの共通変数族での持上げ。4,039区間4,532形式中の未選択1,110終端は実証人。THIRD の数値的な `E≤3b` という結論をこの残差に使うのではなく、一般局所ゲートのみを使う。 |

## C. smallWide / narrow / upper47 の引用所要条件

* **smallWide (`13≤a≤24,b≥65`)**:
  `1660eff1…/2026-12-16/twelve-sixtyfive-and-seam-atlas/PROOF.md` 第3主張。
  **十二行定理単体ではない**。`b≥600` は `5c588297…/nine-ten-and-core-fans/PROOF.md` item 2
  (`9≤a≤24`)。この大幅枝は `0<d≤3b/4` を NINE_TWENTYFOUR、
  `3b/4<d≤L−6` を SEAM_9_24、`c≥2L−5` を CORE_FANS とする。
  `65≤b≤599` は A の共通既済枝を除いた後、
  下 `L+5≤c≤2L−6` を NEAR12（実際の SPLIT_LADDER §§1–4 と完全有限選択）、
  上 `c≥2L−5` を `65..273` MARKED_ATLAS と `274..599` NARROW_FANS。
  273/274 と 599/600 に欠落なし。NEAR12 の数値結論を b≤64 に流用しない。
* **narrow (`13≤a≤24,a≤b≤64`)**: A の後の下側は
  `406860f…/complete-rectangular-h3/LOWER.md` §§1–3 + PACKETS31。
  `13≤a,c≤2L−6` なら `E≥⌊ab/3⌋>3b`（ここでは除く前から成り立つ）。
  LOWER の明示個々のゲートは 13,169 canonical + 1,192 divisible +255 reduced +
  9,250 centered +2,376 Hall +146 split +11 extra +31 packets = 26,430。
  すべて区間が単集合なので、ここでは c 射影は不要。CENTERED の a≥25 定理を
  呼ばず §§1 の個々の本物の十分条件を使用。これは SPLIT_LADDER §4 の
  **共通受信パラメータ**の仮定を紙面に明記する必要がある箇所。
  上側 `c≥2L−5,b≥35` は UPPER35 §§1–2、`b≤34` は LOWER34 §§1–4 +
  EXCEPTIONAL_COLUMNS。後者の縮約局所転置は `p=k` を直接のセル／順序対方程式で扱う。
  `k<a` を必要とする MARKED 一般スカラー結論を、その転置小ブロックへ代入しない。
* **upper47 (`25≤a≤47,a≤b<4a,c≥2L−5`)**:
  `fc29f194675232a073a87817aef5ecbf99bffc40` `2026-12-16/all-first-axes-from-25/UPPER47.md`
  §§1–4。既済 `E≤3b` は THIRD。残りの `r>ab/2>2L` は
  `c>L` と `(a−4)(b−4)>8` から従うので、ここで余計な外部仮定ではない。
  初期 positive、divisible（偶数 a の a/2 での可除性を含む）、
  reduced の後に concentration / higher / contact / marked。
  各ゲートは、同じ `(a,b,E)` の下で調べる端を区別する:
  higher の c 単調なスカラー不等式は**下端**、濃縮・整数接触・marked は
  reduced-denominator の末尾連続部分を剥いだ**残る上端**。
  marked は CROSS_COST §1/CROSS_LIFTS の損失上界と同じ `k` の現実の記録導関数の全階数。
  `b-4k>0` を確認し、互いに異なる種類の順序対、自己対、同種別群が実在する場合の
  distinct-copy を検査。自己対の元点を別に取ってはならない。
  各少数ブロックの非零小行列を共通の既約族へ引き戻して同時に成立させ、初めて
  MARKED_FAN §1 が適用可能。局所階数だけで H3 を結論してはならない。
  UPPER47 §4 の **1,699,694 区間 / 3,108,036 形式、47 marked 区間の117補助順序系**
  は、この同時実現と接触排除を組にして初めて証明となる。
* **他の a=25..47 を upper47 に混ぜない**: `b≥400a` は
  `b505b832…/seven-eight-closure/PROOF.md` 「Outer width across all a≥7」。
  `4a≤b<400a` は BRAID_WINDOW（`5≤d≤b`）と PROJECTIVE_COVER（`d>b`）、
  `b<4a` 下側は CENTERED（`5≤d≤L−6`）、上が UPPER47。
  `b=4a` は広側、`b=400a` は外側、`d=b` は BRAID。
  FORTYEIGHT は `a≥48` にのみ使う。ここではその核心幾何は別監査対象。

## D. 有限付録に入れる証明の種類

1. **被覆の完全性（整数のみ）**: finite box で独立に全 c を走査してから
   `(a,b,E)` の区間列と突合せる。大きな上側箱では
   `E=⌊abL/(L+c)⌋` から別方式の個数（各 `a,b` で `E≥3b+1` となる
   最大 c）を照合する。統合 `coverage_counts.log` は narrow の
   `9,064 short/diagonal +2,232 early +224,761 THIRD +26,430 lower +
   103,368 upper=365,855` を確認するが、**これだけでは階数を証明しない**。
2. **既証明の幾何学ゲートへのデータ**: LOWER/NEAR12/FIRST–FOURTH GAP 等の
   整数割当、ラベル支持、実スロット占有と導関数の配分を復元。
   `LOWER` と `PACKETS31` のキーは実際に等値照合。
   PACKETS31 の31形式は 481 plain、22 charged packet（18 完全、4 の `2+1+1` 型）
   を含み、charged を使うのは7形式。元の通常行の依存から、受信先への射影より前に
   係数商への全射を証明する。局所個数の一致だけでは足りない。
3. **有限の実接証人**: BAND §1 の不変量が保持するのは live 写像の階数ではなく
   **全** パラメータ空間の次元。退役済みの隠れ核を勝手に捨てられない。
   `GF(1009)` で最後の零化を判定し、その全接行列の整数小行列を標数0へ持ち上げる。
   C++/seed は正確な固定因子の符号化であり、確率的な成功率を証明に使わない。
4. **幅一般化／有限上側での補助差分証人**: UPPER35 では **53,416 区間 /
   77,642 形式 / 1,273 補助系**、LOWER34 では **15,783 区間 / 25,726 形式 /
   3,031 補助系**。後者の全4シャード (758,758,758,757) が必要。
   モジュラーな pivot chart は、分母が GF(1009) で非零の小行列を明示し、有理整数式に
   戻して分母を払う。任意の核次元が標数間で保存されるとは主張しない。
   UPPER35/LOWER34/UPPER47 の局所モデルで「rank modulo p ⇒ 現実の共通点上で
   全接階数」を直接言わず、共通点上の補助記録全射と別の接触排除を記す。
5. **再現性**: 統合ピンの REPLAY.md から SHA256、`packets31.py`,
   `lower.py`, `upper35.mjs`, `lower34.mjs --shard=0,1,2,3` を参照。
   UPPER47 は別凍結パケットの `upper47.mjs`/log。大きい CSV はパイプでなく
   ファイルへ書いてハッシュする。ここでは既存ログの有無・内訳と本文の対応を
   監査しただけで、再計算や独立再検証をしたとは言わない。

## 結論の限界

上記の**引用の範囲・整数境界**には欠落を見つけなかった。一方、矩形 partition の
整合は幾何学の無条件性の証明ではない。特に (i) lower 各枝と CENTERED の共有点上
同時実現、(ii) PROJECTIVE_RECORD の局所→全体、(iii) FORTYEIGHT §§2–3 の移動方向、
および上側の順序付き差分の元パラメータからの導出は、対応する本物の補題と
同一の仮定を明示して監査すること。条件付き補題の接続や有限数値の照合だけを、
完全証明の独立承認にしてはならない。

### 補足：引用の循環を避ける最小の切り方

* SIX の GAP は早い `460ee1606f18e241b197b20950df43c90e6314b1` からの
  実ラダー／SECTOR 等を用いる。それより後の FIRST_GAP が既済六行を輸入するのは
  循環ではない。七八行の `E≤2b` は WIDTHFREE_SECOND であり、七八行全域を
  輸入する後発 SECOND_GAP の第2固定ギャップ定理ではない。
  THIRD が八行で使うのも `b≤77` の BAND と `b≥78` の POLES に限定される。
* NINE_TWENTYFOUR と SEAM_9_24 は `d≤3b/4` と
  `3b/4≤d≤L−6` をそれぞれ含むので、`3b/4` 非整数でも整数の隙間はない。
  CORE_FANS の 76 固定補助系（319列以下）は、同じ幅の実テンソルを
  76個計算したという意味ではない。
* CENTERED の**大きい範囲の数値ループ**と LOWER で引用する**局所 receiver 補題**
  は別である。前者だけに間違いがあれば後者を無効とは言えないが、後者の
  共通パラメータに穴があれば LOWER の該当分岐にも波及する。
  PROJECTIVE_RECORD は上記の広幅・大差分岐の核心であり、UPPER47 に重ねない。
* FORTYEIGHT の監査を狭くする代替候補として、より古い `1660eff1…` の SIXTYFIVE
  は `a≥65` を別の見出しで扱う。ただしその独立依存の全監査をしていないため、
  このメモはこれを未確認の FORTYEIGHT 部分の無条件な置換とは主張しない。
