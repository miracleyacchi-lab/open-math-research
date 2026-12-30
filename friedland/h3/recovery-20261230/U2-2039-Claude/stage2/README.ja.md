# 長方形H3　U2 継続作業の返却（Claude、第2段）　2026年12月31日

**R（`claudeU2Closed`）の無条件証明はまだ得ていない。** 本段の検査済み成果と、正確に残る型を記す。全 .lean は前回と同じ厳格設定（-j1、-DwarningAsError=true、-Ddebug.skipKernelTC=false、-Dexponentiation.threshold=32000000）でコンパイルし、別プロセスの `leanchecker -v` が終了コード0、`replaying M` を出し、`error:|sorryAx|warning:|Lean.ofReduce|trustCompiler` を含まないことを確かめた。公理は propext、Classical.choice、Quot.sound のみ。

## 1. 8形式のうち7形式を証明（main 系統）

`lean/ClaudeTops7.lean`（import：ClaudeP3Close、StarGrid1104、Bridge1084）。

| 定理 | 形式 | 方法 |
|---|---|---|
| `RectangularH3.SmallW.Raw.ClaudeP3.g02 : GridSpan 5 19 34 58` | 02 | starModel1104 (R=5) → lower1084 (w=0) → ratio1063 (p,q)=(17,7) |
| `…g03 : GridSpan 5 20 35 61` | 03 | R=6、(12,5) |
| `…g04 : GridSpan 5 21 37 64` | 04 | R=6、(12,5) |
| `…g05 : GridSpan 5 22 40 68` | 05 | R=4、(17,7)（qr=p(r−c) の等号） |
| `…g06 : GridSpan 5 23 41 71` | 06 | R=5、(12,5) |
| `…g07 : GridSpan 5 25 46 78` | 07 | R=4、(22,9) |
| `…g08 : GridSpan 5 38 98 134` | 08 | starModel1104 (R=3) → flex1084、(k,q,p)=(3,4,15)、pd=qE+1 |

02〜07 は s>2m なので model1063・owner1085 は使えないが、s>3m、d<b−3、R(s−2m)≤d+2、d≤R(s−1) を満たすので `starModel1104` が Model1084 を与える。全ての仮定は個々に `decide` で検査し、自然数減算に頼らず元の不等式の形で与えた。

## 2. 残る1形式　01：GridSpan 5 18 30 53

正確な型：`RectangularH3.GridSpan 5 18 30 53`。L=21、E=37、d=16、m=2、s=5、h=r−c=23。

調べて不成立だった経路（いずれも不可能性の証明ではない）：

* Model1063／1084 を与える既存定理（model1063、owner1085、starModel1104、multiModel1110、Window1080、Mid1093 の precut 系）は全て `d<b−a+2`（ここでは d<15）を要し、d=16 で外れる。
* 第24版 §6.110（d≥b−a+2 の場合の定理6.59）と系6.60：r=Σnᵢ（nᵢ≤18）、nᵢd≤kᵢE の分割で Σkᵢ の最小は 24 で、h=23 を超える（余裕は 23·37−53·16=3 しかなく、16 個組の余裕が 3 で残りが余裕0を要するため）。
* Pivot の接触価格 `price6`：(p,g)=(6,1) だけが失敗（左辺186、右辺182）。同じ計算で k=7 なら全ての (p,g) で成立する。ただし k=7 の印付き検査は、表(45) の k=7 の標点 (9,12) では b=18、E=37 に収まらず、(18,37) 型の k=7 標点の証明書・`Matches` の変種・`byShape` の対応がどれも存在しない。
* Proofs65 の二元ブロック探索、Optimal65 の `anyAxis`、単一比率、二種類の行（flex1084）：いずれも解なし。
* 原稿上の扱いは付録P.4 の「d≤L−2 は N.2 上段」で、M.2 の座標を限定した有限消去。これに当たる Lean の枠組みは未整備。

## 3. small 系統への移送基盤と R の同値（進行中）

`join/ClaudeJoinA.lean` は JoinV1306 と同じ方式の移送プログラム。基底は small 系統の `BoxAA1315` で、JoinedV1270（U1_Handoff の Root133 を要し再現不能）を使わない。main 系統のオブジェクトから S の定義（trim1112、bounds1086、region1086、further1094）、`whole1293`、`whole1314`、ClaudeP3 の各定理を、addDeclCore（doCheck=true）で依存順に再検査して加える。同名の既存宣言とは型・値の一致を照合して記録する（MISMATCH 行）。この移送が終われば `build4/ClaudeR1315.lean` で次を示す。

```lean
theorem RectangularH3.ClaudeU2.r1315 :
  secondPort1113 (after1267 S) ↔ secondPort1113 (after1315 S)          -- 仮定なし
theorem RectangularH3.ClaudeU2.r1324 (g01 : GridSpan 5 18 30 53) :
  secondPort1113 (after1267 S) ↔ secondPort1113 (after1324 S)          -- band5 を除去
```

実行状況は本文末の記録を参照。

## 4. 残余の規模（数値の下見、証明ではない）

`records/census_a5_b94.csv`。a=5、b<94、階数区間の右端、E≤3b、L+5≤c、E<d²、band5 の外、CurrentP71.hard を満たす形式（R の他の列による除外は考えていない上界）。

| 区分 | 件数 |
|---|---|
| 既存の模型（star／owner／multi／model1063）＋単一比率か flex1084 で閉じる | 737 |
| d<b−3 で模型はあるが比率・flex が無い | 46 |
| b−3≤d≤b−2（§6.110 の模型が要る。あれば単一比率で 60/65） | 65 |
| d≥b−1（高欠損側、第8章） | 1,205 |
| 計 | 2,053 |

既存の UseZ（pay5Z、rem5Z）は b≥25000 でも `b≤d+3` の側を残しており、d≥b−3 の領域は第一辺5で全ての b について未形式化。第一辺6〜8も同様の構造が見込まれる。R の完成には、第24版第6.110節と第8章の高欠損側の形式化が必要になる。
