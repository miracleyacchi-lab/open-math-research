# 実際の起点と論文差分

固定SHA 507ce481057cbbc7cb896c6c7a3988204be386f1 と研究ブランチ先頭を照合して一致。P28は RectangularH3.Backwards107.official_after_adaptive_remainder_2258 : H3Exact ↔ Ends scopeAfterAdaptiveRemainder2258。実定義は先行P27への afterHit scopeAfterAdaptiveSecond2258 remainderActualHit2258。Cap P a b c は c+1<Upper a b → P a b (c+1) → expected a b (c+1)≠expected a b c。祖先のCapを最新の一つで置き換えない。

[Left to Solve の H3 の公開Lean型](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) のモジュール名 OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1、公開型の上端が厳密、丸め、格子 0..2abc、標点を先に選ぶ順を、既受理 Target/H3Exact、Literal107 の私的 Reference.strict_literal と照合した。研究側の定義的等式を公開提出の合格とは数えない。未受理の完全 Ends はそのまま残る。

V20 PDF 746頁、V21 PDF 749頁と各対応ソースZIPを実際に取得。PAPER-SHA256SUMS が対象。日本語本文と src20/21 を照合。両版の audit.py は保存表だけを照合し成功。今回、大規模な central/verify.cpp の総スキャンは再実行していない。V21 README がいう新規範囲以外に一般幾何が証明済みであるとは仮定しない。

|分枝|V20→V21で変わる算術|最新公式残存の扱い|
|---|---|---|
|V.6 中央 (25≤a≤163, a≤b<30a, 5≤t≤L−6)|詳細7,669,103→2,729,966。4,939,137件を短い第五判定へ。V21の一点葉総数8,048,883、訪問17,483,577は不変。|P28/P29の全残存件数でも、Leanの既受理範囲でもない。実幾何7.38・8.6・8.7・8.18の採否は各入口で原ロスターと同じ証人を確認。|
|V.6 三つの剰余最大値 (src21/proof.tex)|W(u)=Au+Q((u+h)%a)+Z((u+2h)%a)。正係数の離散上昇を使い、入力三候補 wrapPred a (j h) の最大で全剰余上界を取る。|V21ThreePeaks2320で、剰余が初めて折り返す直前まで進める構成を検証。h=0や複数の折返し候補の一致を許す。実Cの平均・幅を式(81)へ戻す義務は別。|
|T.2–T.3 (a=12..24)|詳細6,540,650→156,772、一点葉合計242,477。最終1936分割は旧表と一致と記録。|新V.6入口をこの軸にも使うが第一判定の a≥25 を保持。特定の第三ギャップ E=t(L−t+1) と単なる c−L=3 を混同しない。全残存の削減はまだ閉じない。|
|V.3/V.4/V.7|V.3の共通kは隣点78,713件に適用、単独31,205。V.4は161順序対が解析的、175順序対の有限体消去。V.7は周期再利用、割当形式11,981は同じ。|数値上の被覆と実標点・商・全階数を分ける。固定G29の60組はこのV.6/8.18の旧証人と異なる。BAND別証人の一部受理だけで既定路を停止しない。|

CentralIntervalChecker2320 は葉の実入口が正しいという仮定の下で、二軸分割が対角線 t+8≤a+b 内の点を落とさないことを証明。空判定だけを根に適用する等の仕様漏れを許さない。巨大な外部証明書はここでは生成・検証していない。現在の実カットは別のP28以降の累積根経路で検証する。

限定再現: V21SingleDispatch2320.cpp は V20 / V21 の central.cpp の main だけを改名した作業コピーを別名前空間に読み込む。最初に見つけた (a,b,t)=(25,219,229) で V20一点区間判定0、V21一点区間判定5、E=1858、R=3617。これは外部算術の差分を示すだけで、この点が最新Scope+Capに属することや無条件GridSpanを示すものではない。禁止候補数上界のLean補題では |候補リスト| と符号付きΔの巡回和の証明を別にし、count をNatへ誤って切り捨てない。
