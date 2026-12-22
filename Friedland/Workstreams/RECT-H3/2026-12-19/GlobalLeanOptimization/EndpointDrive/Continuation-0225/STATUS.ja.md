# 長方形H3 2026-12-23 02:25開始分・確定
基準 f9355de8d3b04df417a4909f4949bc8e81a7cdeb。第4版、統合稿、V24、既受理成果は保全。研究ブランチのみ。PR・公式提出・CI・有料runnerなし。

## 実際の新公式根（新規公式切断1、全13葉閉鎖0）
RectangularH3.Backwards107.official_after_lower_odd_boundary0225 : H3Exact ↔ Ends scopeAfterLowerOddBoundary0225
P26 := afterHit scopeAfterEvenOwnerTwoAlt0143 lowerOddBoundaryHit0225。
Hit := ∃ h m : ℕ, 3≤h ∧ m+1=h*(h-1) ∧ a=2*h+1 ∧ b=2*m+1 ∧ c=2*m+2*h。
元P25 Strict/Scope/Cap生存 (7,11,16;39) に同一実配置の幅1 donor roster を供給。RectangularH3.EarlyTransport46.LowerOdd0143.grid_odd_even_boundary0143 {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) : GridSpan (2*h+1) (2*m+1) (2*m+2*h) ((2*h+1)*m+(h+1))。
RectangularH3.Backwards107.valid_lower_odd_boundary0225 : Valid lowerOddBoundaryHit0225。
source fbd19902a7770973d83851f712ea1880ca02b5d906bb5452a4ee964bf43aae1c; native/fresh object 804f779506875380f54b10317f841cf218face5c20ba731c3d734fc5f13faa1d。6893 mains、11715 companions、frontier0、graph ce87eecdff4b5e11fe6a42bb5c75edc952c00a5f3eb9ba578ee82dd3b1258129。native strict2.678s/3446740KiB, audit2.264s/3411816, K3.527s/3094812。fresh strict2.508s/3447156KiB, audit2.265s/3413760, K2.547s/3096348。標準propext/Classical.choice/Quot.soundのみ。空選択再生で同一SHA。原根及び既受理の全祖先条件を保持。
P26 exact archive 7733b155f6af7db3258c4431490e9f916a63d18404913ede73e6093530137f67、OfficialReplay/P26-LOWER-ODD-RESULT.md、P26-LOWER-ODD-ACCEPTANCE.tsv。
RectangularH3.Backwards107.official_p26_early_reduced0225 : H3Exact ↔ ReducedLeafInputs0013 p26EarlyGuard0225。strict2.661s/3450872、audit2.251、K受理。13葉のGuardはP26∧Cap P26。全域入力は未供給。

## BAND91 公式接続
42/42実carry・4/4終端、band91_grid2333 : GridSpan 13 13 91 134 と singleton Valid、61carrierの8178宣言は再検証なし。isolated Bの残5はすべて実受理。BelowThreeの元22秒停止はValidの独立小型module化で解消（追加helper1）。Bは22/22変更provider+helper。B24 6797 mains、B25 6801、B25 source 80416f62… obj3472b7bfb3084c7c3d2f9534021f0aba3d4f0a6b6aa3d8cabb24af7faa9c58c3 strict2.708/3428796、audit2.318、K3.891。原P25とは別obj。B-live実生存合格（原P25 liveと同じ真の型、strict2.505/3433180、K3.172）。B最終（P25+BAND）6964 predecessors、11715 companions、strict2.302/3432260 exit134 interpreter memory. header-only独立診断2.247/3432224 exit134：証明本文到達以前に同じimport時障害。audit/K/fresh未起動。
C: 最新P26基準、33実import名除去、13新しいkernel addDecl checked providers、117保持宣言（型、universe、値、種類・安全性を照合）。既存102+61BAND provider全てbyte不変。全13 strict/audit/K。C13 raw old2344776→1984056 B、33名分14018112 B、総実選択削減14378832 B（vs同じB+P26）。C26 native same804f7795… strict2.157/3420700、audit2.352、K4.568。C27 actual 6937 predecessors,11715 companions, strict2.978/3434748 exit134。D: 9 additional actual paired providers、45保持宣言、125未参照診断宣言除去。raw6163184→235384 B、追加5927800B削減。D26 actual same804f7795… strict2.301/3418916、audit2.410、K4.076。D27 actual 6937 predecessors,11715 companions, raw1696415320 B、元の同じ最新P26+BAND未削減参照1739830080Bとの差43,414,760 B。strict2.481/3432908 exit134, audit/K/fresh未起動。いずれも条件付き成功や公式除外に数えない。資源上限は変更なし。raw bytesとRSSを区別。
RectangularH3.Backwards107.band91_live_p26_0225 : Strict 13 13 91 ∧ scopeAfterLowerOddBoundary0225 13 13 91 ∧ Cap scopeAfterLowerOddBoundary0225 13 13 91（strict2.469/3453540、audit2.421、K3.372、標準3）。BAND91公式残存。「数学的未証明」でなく実公式import資源障害。B/C/D同一失敗の再試行禁止。次は実到達DAGで大幅な削減を保証する経路のみ（102 retainedの必要647宣言や旧rootの実不要推移依存を個別監査、既受理61carrier再構成なし）。
原ログ・実グラフ：OfficialReplay/B-CANDIDATE-0225-actual、C-CANDIDATE-0225-actual、D-CANDIDATE-0225-actual の各tar.gz分割束、C/D-INPUTS は新証明の旧exact入力のみ。受理済み部分の旧SHAを維持。

## 早期・小欠損・OUTER
P26 c=L の両奇 h≥3 では m+1<h(h−1) が実Scope残存条件。少なくとも一辺偶の c=L は旧Spareで既除外。c<L、両奇境界の下側、t=1..4のその他の必要領域は残る。a=5両奇境界は既存OddPencilの実算術接続（追加公式cutではない）。t4 aまたはb偶は scopeAfterEvenSmallShort0058上 b≤a²−a。正確な型・ログは Audit/EARLY-STATUS.ja.md と METRICS。
RectangularH3.Backwards107.small_deficit_p26_iff_rank_top0225 : (∀ {a b c : Nat}, Strict a b c → p26Guard0225 a b c → deficit a b c≤3*b → Goal a b c) ↔ SmallDeficitRankTopInputs0225 scopeAfterLowerOddBoundary0225。p26Guard0225 a b c := scopeAfterLowerOddBoundary0225 a b c ∧ Cap scopeAfterLowerOddBoundary0225 a b c。実89祖先Validのみ、真のHit又は同rankの次点から幾何回収する有限帰納、H3Exact/Endsの循環仮定なし。r=ab−E、1≤E<ab,E≤3b、lo=max(b+1, floor((r−1)L/(ab−r+1))+1)、hi=min(Upper−1, floor(rL/(ab−r)))、lo≤hi、hiの実P26 ∧ Cap P26からGridSpanが必要。空区間除外済。右端実幾何未供給の全件は残り、BAND91一件では全域閉鎖しない。
RectangularH3.Backwards107.outer_positive_through_four_p26_0225 {a b c : Nat} (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) (h1 : L a b<c) (h4 : c≤L a b+4) : ¬scopeAfterLowerOddBoundary0225 a b c。実t4奇奇PureNumericRoster1858、他偶奇旧Spare、旧t1..3を消費。strict3.031/3432436、audit2.381、K11.066/3080920。既存cutで実空性、公式切断増分0、全outer leafではない。旧条件下の実無条件GridSpanも受理。旧高欠損/その他既受理を再走なし。

## X.2
同名衝突を実依存から除去した薄型X2CotypePhysicalTargetPoint1419と、実original H0上のShortAmbient、実同一raw receiver、same raw H0絶対rank読戻し、i/j/g ThreeSlots、actual none-g source/target、actual empty-WP j slotを厳格・独立受理。RectangularH3.X2.x2_actual_short_mixed_H0_witness0225 の実合成R7 strict19.991s peak2571976KiB、audit1.781s、independent K9.587s peak2187452、標準3。source 3e61ef868e832c2a099a2ce2c28fd4812a31b583c3fb00770f056cdd50c38750; object e7d6216b98e30a3640a7750be12bf1c3ccc2b7cdec30be0e475b701063507fc7。六distinct short marked-i/starless-j/none-gの原物理W/W' / N・同じ六原係数範囲、実i/j/g slotsおよびg/p zピボットを実構成し同じrawのnativeProfileMatrix0245 (∅) rank=card coreMark0134 を供給。hOwner/hRank/hReadの別供給を仮定しない局所H0証人。原六ラベル・容量・短枝・literal Ui/Ug/P・固定SY Jref-top・e/eZ・独立j基底の入力は残る。全受け手、marked-j/none、short/long、w=0,r=0、非distinct、k>2の実previous p、全Hall同時、同じM,d,Lのh0/hReadは別。詳細 Audit/CENTRAL-STATUS.ja.md。
## 全13葉
正確な定義 Audit/REDUCED-LEAF-TYPES.lean、P26残差 Audit/P26-RESIDUAL-DELTA.ja.md。early/smallDeficit先行、他11葉にL+5≤c,3b<E、firstAxes7≤a≤12、projective b<400a。全13葉閉鎖0。新規公式cut1、BAND cut0、H3Exact未証明。新規局所受理数を証明率とはしない。
