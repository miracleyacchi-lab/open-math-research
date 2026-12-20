# MARKED の実共有raw chart Lean 部品
実グループ g の同じ未標識積にX・Y座標を一度だけ割り当てる依存和 SharedVar。順序グループ対の PairVar はその二群に属する変数の部分型。自己対では srcVar/tgtVar が等しいことを定義と証明で固定し、別群は同じ型でも別座標。選択座標標識は変数でない。従来の ModularLift で評価した整数minorを mod p からℂへ持ち上げ、PacketCharts.Chart.all と rename によって各局所証人を同一共有raw chartへ引き戻す。単なる局所 Chart 仮定でなく、局所整数証人と有限体minor非零を入力に取る。非零共通多項式に対する既存格子補間から自然数座標の同一raw証人を出す。

117は47記録から再利用される**鍵**の全体であり、a,b,k,群構成が異なる記録を同一物理空間に入れない。各実記録に1つの MarkedLayout と実群添字 G、通常 I=G×G。異なる実群が同じ型の場合に非自己鍵、同じ実群には自己鍵を選ぶ。原標識2行/1行テンプレートと実標識の低行順列を明示して差し込む。

正確な未供給:
1. 原稿の raw a,n,m と標識固定で作る整数多項式行列 R,D,P の実セル・積ベクトルreadback。
2. P,D 最小pivotの決定から、自由座標 det(P_pivot) I, det(D_pivot) I、pivot座標 −adj(pivot)・freeBlock で、同じrawから J#,F# を作る。元 C のJ,Fは mod 記録であり、剰余の整数liftを特性0核にしない。pivotの非零で J#/F# の核張り・quotient基底を示す。
3. 同一rawの J#/F# と raw x,y から元MARKED_FANの M# を多項式で組む。特定rawから評価/還元したとき元チェック済み M_mod の同じ選択minorと一致（単元倍率可）。調べた4例の WITNESS JSON は整数座標・mod基底・pivot番号まで揃うが、この式生成および actual differential kernel との Lean 読戻しがまだない。
4. 47記録の全実鍵に 1–3 を与え、common_raw_gates の hread に実微分消滅を渡す。既存のMARKED/Krylov数値だけではhreadは出ない。その後に記録支配性、同一実接触束、CROSS_COSTと区間被覆。rawの補間範囲は共通多項式次数依存であり、最終 0..2abc 格子をここから無断で主張しない。
