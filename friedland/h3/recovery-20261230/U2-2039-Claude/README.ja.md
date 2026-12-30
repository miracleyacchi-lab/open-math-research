# 長方形H3　U2 の作業返却（Claude）　2026年12月30日

**R（`secondPort1113 (after1267 S)`）の無条件証明は未完。** 今回は検査環境を復元し、R の列を記録し、範囲分割の網羅性と、第一辺5の §7.54・付録P.3 第一群の範囲を8個の明示的な形式まで Lean で縮約した。以下の .lean は全て `-DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -j1` で厳格コンパイルし、別プロセスの `leanchecker -v` が終了コード0で `replaying M` を出し、`error:|sorryAx|warning:|Lean.ofReduce|trustCompiler` を含まないことを確認した（`records/check.times`）。公理は propext、Classical.choice、Quot.sound の範囲。sorry、admit、native_decide、追加公理は無い。

## 成果

### 1. 範囲分割の網羅性（small 系統）

`lean/ClaudeSplit1267.lean`、import は `Cut1267` のみ。

```lean
theorem RectangularH3.Reduction980.ClaudeSplit.split (S : Backwards107.Scope) :
  secondPort1113 (after1267 S) ↔ Block5 S ∧ Block6 S ∧ Block7 S ∧ Block8 S ∧ Block14 S
theorem RectangularH3.Reduction980.ClaudeSplit.splitB (P : Backwards107.Scope) :
  secondPort1113 P ↔ secondPort1113 (part (fun _ b => b < 25000) P) ∧ secondPort1113 (part (fun _ b => 25000 ≤ b) P)
```

`BlockK S = secondPort1113 (part (fun a _ => 条件) (after1267 S))`、条件は a=5、a=6、a=7、8≤a≤13、14≤a。正確な型は `records/VerifySplit.lean` で再 import して照合した。列の記録は `R_COLUMNS.ja.md`。守り `ScopeRankTopGuard0711` により各階数区間の右端 c だけが義務になることもそこに記した。

### 2. 第一辺5、15≤d、b<6d、5d≤4b+8（§7.54、付録P.3 第一群）

work/run にあった未検査の14本を**無改変で**（SHA-256 は共有版と一致）コンパイル・検査し、次を得た。

| 定理 | 内容 |
|---|---|
| `RectangularH3.SmallW.Raw.Pivot.all : Pivot.Checks` | 標点 (8,18) の7問の証明（PivotAA98001、PivotAA98Side、PivotAAKeys） |
| `RectangularH3.SmallW.Raw.fam58 : Family 5 8` | FamilyAA58（ProofM03020 を含む） |
| `RectangularH3.SmallW.Raw.verifiedStarAA : StarAA` | TriAAS001（Part3、Part6 を含む）と TriAAStar |
| `RectangularH3.SmallW.Raw.Pivot.count16` | 499組のうち available でないものは列挙の16組（decide +kernel） |

これで dot の数値予測「499組から16組」は、Pivot.reduce16 の三つの仮定も含めて無条件の定理になった。

続いて `TriAAP3Pay` を修正した `lean/ClaudeP3Pay.lean`。修正は次の三点だけで、判定条件を件数に合わせる変更はしていない。

* 鉛筆の判定は `CurrentP71.hard` の4番目の項 `Gate 5 c b r` で、その区画数は `slots 5 b r = min 5 (r/(b/2))`。値 3、4、5 を別々に列挙した（下書きは取り得ない 7 を要求していた）。
* `CurrentP71.reduce st rfl` と expected の等式を渡した。
* 下書きは `pending`（499組）から絞っていたため `divCase`・`prior` の組が残り、`restP3.length=305` と全組の非該当が同時に偽になっていた。`afterPrior`（330組）から絞ると 305 組で、`restCount` が成立する。

その上の `lean/ClaudeP3Join.lean`、`lean/ClaudeP3Close.lean`：

```lean
theorem RectangularH3.SmallW.Raw.ClaudeP3.left8_eq :
  left8 = [(18,16),(19,15),(20,16),(21,17),(22,17),(23,18),(25,19),(38,15)]   -- 16組に支払判定を適用

theorem RectangularH3.SmallW.Raw.ClaudeP3.reduceTop {b c d : ℕ} (st : Strict 5 b c)
    (eq : deficit 5 b c = L 5 b + d) (hd : 15 ≤ d) (lo : b < 6*d) (hi : 5*d ≤ 4*b+8)
    (top : c = Backwards107.smallRankHigh0225 5 b (expected 5 b c)) :
    GridSpan 5 b c (expected 5 b c) ∨
      (b,c) ∈ [(18,30),(19,34),(20,35),(21,37),(22,40),(23,41),(25,46),(38,98)]

theorem RectangularH3.SmallW.Raw.ClaudeP3.closeTop (h : Tops8Goal) … : GridSpan 5 b c (expected 5 b c)
```

`reduce13` は守りを使わない版で、残りは13形式（`points13`）。正確な型は `records/VerifyP3.lean` で照合した。

### 3. この範囲で残る正確な型

```lean
def RectangularH3.SmallW.Raw.ClaudeP3.Tops8Goal : Prop :=
  GridSpan 5 18 30 53 ∧ GridSpan 5 19 34 58 ∧ GridSpan 5 20 35 61 ∧ GridSpan 5 21 37 64 ∧
  GridSpan 5 22 40 68 ∧ GridSpan 5 23 41 71 ∧ GridSpan 5 25 46 78 ∧ GridSpan 5 38 98 134
```

階数は `tops8_r` で decide 済み。証明ではない事前の数値確認：8点とも CurrentP71.hard の除外（E%5、E%b、三向きの鉛筆）に当たらない。Proofs65 の二元ブロック探索 `candidate65.solve` と Optimal65 の判定 `anyAxis` はこの範囲の13形式全てで不成立で、(8,18) 以外の標点・型の法 p 証明書が必要と見込む。この8点が R の他の列（usableStrongZ 等）で既に除かれているかは判定していない（範囲述語に決定手続きが無い）。

## R 全体で残るもの

`split` の5ブロックのうち、今回減らしたのは Block5 の上記の部分範囲だけ。残りは次の通りで、いずれも無条件にはなっていない。

* Block5：上の8形式、d<15、b≥6d、5d>4b+8（第8章の高欠損側）、b≥25000 の 2b<3d+30 側。
* Block6、Block7：MiddleAA1311、WidthAA1312/1313、BridgeAA1318.section755、HeightAA1316 の外側（BoxAA1315.outside1315、sevenLeft1315 の条件）と小さい b。
* Block8（8≤a≤13）、Block14（14≤a）：BoxAA1317・upper55U2 の仮定の外側、b<25000 の有限部分。
* AllAA1324（work/run）は今回コンパイルしていない。BridgeAA1318 が JoinedV1318 を直接 import するため、他の main モジュールと同じファイルで読めない。

## dot への受け渡し

* 新しい定理は main 系統にある。R（small 系統）へ移すには JoinV 系の宣言移送（addDeclCore、doCheck=true）が必要。restored133（U1_Handoff）が無いので今回は実行していない。
* import：`ClaudeP3Close`（これが ClaudeP3Join、ClaudeP3Pay、PivotAAKeys、PivotAAList、FamilyAA58、TriAAStar と各依存を引く）。
* 依存コミット：研究データ e84ba23c（20261230）、e09b5dff（20261229）、a38138f3（20261227）。環境の詳細と不足名は `ENVIRONMENT.ja.md`。

## 再現

`order.txt` の順に、系統ごとの LEAN_PATH（`tools/lean_path_main.template`、`lean_path_small.template` の `$U2` 等を展開先に置換し、作業ディレクトリを先頭に置く）で次を実行する。

```bash
ulimit -s 262144
lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o M.olean M.lean
leanchecker -v M      # 出力に "replaying M"
```

`tools/mk.sh`、`tools/check.sh` が同じ設定。所要時間は `records/build.times`、`records/check.times`（2コア・メモリ8GBで最長は PivotAA98001 のコンパイル721秒、検査402秒）。`objects/` に生成した .olean を収めた。`records/Probe3.lean` は `#eval` による件数の下見で、証明には使っていない。
