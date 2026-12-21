# P21の残存義務（基準 1ea9c545a500e2a92309b6b3f01d7033b2d75030）

固定根は RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018。
最終供給は任意の自然数 a,b,c について (Strict a b c) → P21 a b c → Cap P21 a b c → GridSpan a b c (expected a b c)。Strict は 4≤a≤b<c<(a−1)(b−1)。Cap P a b c は c+1<Upper a b → P a b (c+1) → expected a b (c+1)≠expected a b c。各 afterHit P hit は P ∧ Cap P ∧ ¬hit。Cap full を外さない。新切断は Valid hit（任意のStrict点で hit→Goal）の実証人を all_iff_ends と afterHit_iff で累積根に消費する。

以下は凍結 Coverage.partition の各候補と Strict∧P21∧Cap P21 の交差である。表は重なりを含む候補の整理であって、全域の新規被覆、端点数、互いに素な再分割を表すものではない。

| 既存枝 | P21に残る出口と未供給入力 | 既存・新規の選択 |
|---|---|---|
| firstAxes（a≤12） | SIX_ONE 等を除いた原ロスターの接全射 | V17 8.8（5≤a≤11）、旧7.32・上側・中央・有限Uを分離。付録Uから必要な物理代表だけ選ぶ。 |
| largeFirst（48≤a） | 実配分または同一商の指定と接触矛盾 | V17 8.12/8.15/8.17の閾値を照合。8.13–16の一般微分・原配置の入力が未供給。 |
| smallWide（13≤a≤24、65≤b） | 中央は共通第二因子と容量・配送、上側は同一点の接触排除 | V17 8.4を8.36–55・付録Tと7.27に分ける。数値条件だけではGridSpanなし。 |
| early（c≤L+4） | 短い第三辺の残存物理点、または第三ギャップの実配送 | 7.32(4)の幅条件、残りのS.3–5、一般G9/G2は別入口。A17の実証人は該当点に限る。 |
| smallDeficit（E≤3b） | HIGHER/FIVECORE/POLESと小欠損幾何、BAND・D8の実単射 | t=0予算の整数化はP21の判定簡素化であって新Hitではない。他の幾何仮定を落とさない。BAND M.2 / D8 6.79は別配置。 |
| smallLower（13≤a≤24,b≤64,L+5≤c≤2L−6） | 旧7.32(2)の予約・同時配置と実列単射 | §7.76–84／付録S。8.4の紙面上の結論は別のLean証明ではない。 |
| smallUpper34 / smallUpper35（同a、幅≤34／35–64、2L≤c+5、3b<E） | 同一配置での幾何・容量・階数 | 7.32(2)または7.27の読戻し。幅ごとの真正入力を供給。 |
| outer（25≤a≤47,400a≤b） | 同一パラメータの全受信先の実配置 | V17 8.15の幅閾値には入るが§8.81–89の共通列指定のLean出口が必要。 |
| braid（25≤a≤47,4a≤b<400a,L+5≤c≤L+b） | 同一実ラベルへの輸送と共有費用を含む全射 | V17 §9.3の広幅中央は分類であり証明ではない。8.15/17との実交差だけを代替候補とする。 |
| projective（25≤a≤47,4a≤b,L+b<c） | 実記録・商・費用が同じ物理点に属すること | c>L+b と c≥2L−5 を同一視しない。 |
| centered（25≤a≤47,b<4a,L+5≤c≤2L−6） | 同じPlan.paintから配送・容量・接生成 | CENTERED 7形式を再走しない。G29はこの側に交差し、8残差または別の無条件物理証人が必要。 |
| upper47（25≤a≤47,b<4a,2L≤c+5） | 117鍵の同一raw配置、実階数からの出口 | 全件必要と仮定せず最新Scopeと交差。他の紙面閾値を使うには先に実入力を供給。 |

既受理 band_live_after_a17next5_2018、d8_live_after_a17next5_2018、g29_live_after_a17next5_2018 を再検証せず使用。必要なのは順に GridSpan 13 13 95 135、GridSpan 13 38 375 437、GridSpan 25 47 75 608。V17の代替経路は V17-DEPENDENCIES.ja.md。

## 他の一般出口と凍結状態
- 既受理の広幅非Four条件 25≤a,6a≤b,696≤b,expected≠four は現行祖先で既に消費される。Pencil・Spareの向き違い、matchingも同様に二重切断しない。
- 旧 `Packet.Multi.long_of_either_divides` は r が割り切れることと L≤c を要求する。r=a·m なら臨界階数の定義から a·b·c≤r(a+b+c−2)。a>0 を同じ辺から約分して b·c≤m(a+b+c−2)=r+(r/a)·L(b,c)。これは既消費の Spare.Slice そのもの。b∣r は転置で同様。従ってこの長幅整除枝は allPencilSpareHit0243 の祖先切断に既包含、復元候補9依存はビルドせず停止。紙面6.86の **2r** が割り切れる広い条件まで既除外とは主張しない。
- 凍結 P21 の GitHub ソースと実行元のファイルハッシュは一致。P21-REUSED-RECEIPT.sha256 は前回の原本引用であり、今回の再検証ログではない。

## HIGHER静的予算の整数化・最小k（現行Hitの判定）
記号 l=L, e=deficit, f=e−l とする。l<e≤2l と e<c を保持する。Strict から 0<l、そして 0<f,0<c−l。予算の式は分母を払って
    u=e·(c·l+f·(c−l)) ≤ k·v, v=f·l·(c−l)>0
と同値。f は正規化の前の自然数 E−L であり、e や e/l ではない。n=k−3, B=b−k とした候補窓は
    k_min=max(3,b−floor(e/2),ceil(u/v)),
    k_max=min(floor((a+2)/2),floor(b/4),b−ceil(e/3),floor((2l−1−e)/2)).
特に狭義 2k+e<2l は 2l−1 を使う。自然数の差の飽和は k≥3 と k≤b/4 を伴う実候補で考慮する。
残る (a−1)k≤(a−(3+2(k−3)))floor((b−k)/3) の左辺は非減少、右辺は非増加。窓が空でなければ k_min だけ調べればよい。この判定は既存Hitと同値になることを検証し、真に旧Hit外の幾何を証明したとは報告しない。各受理状態は General の原ログと台帳を参照する。

## 今回受理したP22
RectangularH3.Backwards107.official_after_a17_next6_2018 : H3Exact ↔ Ends scopeAfterA17Next62018。
P22 = afterHit P21 wingA17Next6Hit2018、hit = a=17 ∧ 61≤b≤63 ∧ c=b+18。
P21上に実在した(17,61,79;529)、(17,62,80;538)、(17,63,81;546)だけを追加切断。
各GridSpan、旧P21の存在と現Cap、累積公式同値を別々に監査した。一般のa=17,b≥61や一般G9ではない。
三固定端点のP22でのlive証拠は Endpoints/Source/OfficialA17Next62018.lean にあり、P21の既受理証拠とa≠17を消費する。各GridSpanは残る。

`H3DivisibleClipped.lean` の BRAID/long固定欠損の候補も重複。正しくクリップして E=ab−expected を得た上で a∣E または b∣E なら対応する軸が expected を割るので、上のSpare切断の範囲内。固定欠損のカタログを別の新規 cut として復元しない。
