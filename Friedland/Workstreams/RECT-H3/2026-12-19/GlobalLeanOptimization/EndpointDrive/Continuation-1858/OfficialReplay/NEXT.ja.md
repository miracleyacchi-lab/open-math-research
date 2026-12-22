# 新しい最終公式根（1858）
RectangularH3.Backwards107.official_after_pure_numeric_roster_1858 :
  H3Exact ↔ Ends scopeAfterPureNumericRoster1858
scopeAfterPureNumericRoster1858 = afterHit scopeAfterEvenPureQuota1858 pureNumericRosterHit1858。
pureNumericRosterHit1858 a b c = Nonempty (PureNumericRoster1858 a b c (expected a b c))。
数値ロスターは Fin k に属する元の所有者クラス・整数個数・受信者quota・Hall予算・同一物理接行列向けの受信容量と需要の全型を格納する。任意のクラス数の実ロスターに対して既受理の同一配置 GridSpan(Pure transport102) を消費する。幅や偶奇の追加制限なし。ロスター実現性の証明を省略しない。

新規な実点：旧P2上の Strict, Scope, Cap を (9,108,120) で現行Lean/K合格。実二クラスロスターの整数条件とスロット付番を計算し、その同じ入力から GridSpan 9 108 120 497 を得た。旧P2の偶数一クラス条件は a=9 では不成立。P3で非空の更新であり、件数はこの四点だけとは限らないが全域件数は未算出。旧P0→P1の二点 (32,50,90;848), (34,50,100;935)、P1→P2の一般偶数条件と追加実点 (32,52,92;880) を全保持。最終 H3Exact の右辺全域は未完。公式提出なし。

初回正規受理（同じ共有ロック、Lean 4.33.1 -j1 -M3350 warningAsError、独立 leanchecker）：
  source 41fe400c8925691bfb0ddd9f0f8d594562c6c7242bd047403d1fff56d8028e4f
  olean 40e0404985189b6e19d0550dbdb7f8ec86ea02a2016fb9954410c084f22f0847
  strict 2.612s / 3,405,292 KiB、audit 2.594s / 3,368,584 KiB、K 3.597s / 3,051,816 KiB
  使用公理 propext、Classical.choice、Quot.sound のみ。

BAND91は新P3でも band91_live_after_pure_numeric_roster_1858 を厳格・独立受理。hminSを各所有者のcls逆像に適用すると各重みw≤2でなければならず、weightと隣接の全域条件から所有者対の総和が195以下になる。しかし2R=268なので純数値ロスターと両立しない。この否定はBANDのGridSpanではなく、実残存証明である。

真の .olean ヘッダ5追加。親P2の6658本体に必要な五つのみを追加し、研究2758・標準3905、付属11715を実SHAで照合。裸Leanなし、未解決フロンティアなし。研究オブジェクト全本体の複製はこの差分アーカイブに含めず、固定親アーカイブ・同じ標準パッケージを併用。
