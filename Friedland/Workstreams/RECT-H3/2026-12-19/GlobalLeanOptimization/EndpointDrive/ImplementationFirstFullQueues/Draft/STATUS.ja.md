# G29 固定 38 ブロックの残り4組のLean実装
対象は固定 (25,47,75;608) だけ。長方形H3一般・公式提出は対象外。

4組 (0,1), (2,3), (4,5), (6,7) について、符号つき実点ベクトル、元の共通 roster による合法性、所有腕、第三軸支持、実商座標、左右 leading minor、行列の左右消去順、両側の穴ベクトル、共通2×2、時間テープの行一致、実体への逆持ち上げをソースとして揃えた。提出用の完成証明ではない。固定38ブロック統合の宣言 `grid_fixed_g29_of_exact_tails` の仮定は `SmallExactTails` の8残差行列式非零。

別の Python 照合は実レシピから全物理係数、適格性、消去整合、穴ベクトル、共通2×2、8本の実時間テープ行一致を再確認した。audit.txt は数値照合である。左から残差サイズは (1041,1042),(1030,1028),(961,960),(807,809)。共通2×2の mod1009 行列式は順に232,623,207,674。8残差のLeanランク完了をこの照合から主張しない。

独立カーネル済みの行列実体化は (0,1) の Literal/Address/Allowed/Arms/FullLift/Bank。再利用する G29LastHole/G29PartialPeeling/G29TemporalRowRead も同じ基準で合格済み。それ以外の追加受領は /tmp/h3-conn/logs の同名 strict と kernel の双方が exit=0 のときだけ合格。新規テンプレート展開は検証待ち。無条件の実ブロックは34/38のまま。

検証は既存の共有 guard のみ。推奨順: 各組の Literal → Address/Allowed → Arms → FullLift → Bank → SplitLift/Holes/Peel0/Peel1 → Tail0/Tail1 → 各物理行一致・消去・穴の receipt → 各 All/ReduceLeading → OfExactTails → 最終統合。時間方向証明はこれと別に同じ exactScaled を使用する。既存合格はやり直さない。
