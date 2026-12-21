# D8 22:32 継続：同じ原配置からの Gale 証人

原証人は21:23の固定データ Linked15GF1009.json および57 arms・Q・shared Hと同一。新しい数値探索なし。32～47行の二つの8行物理逆積と全48行の typed linked_core_injective2123、代替列5～7の実商への読戻し・単射・消滅、その全域合成が対象。旧受理分は BASE-SHA256SUMS を元のディレクトリで確認し、再検証しない。

一つの複素共通点上で互いに非共有部が交わらない8個の15標点プールと dim normal ≤ 8 を同時に選び、57個の異なるラベルを得る。7個の互いに素な57ラベルブロックに個別移送し、余り38=7+7+6+6+6+6は実7所有者Directからゼロ拡張で得る。各局所証人が同一点にあるとは仮定せず、common_gale_blocks の共通生変数開条件を使う。最後に56+6=62個の行を Fin62 に置換して既合格 grid_of_gale1920 に供給する。GridSpanが厳格/独立合格した場合だけ既知の同一臨界階数369～375を右端から輸送する。

状態は Verified/SOURCES, Pending/SOURCES, METRICS.json, log/*.accepted が正本。run-paper-missing.sh は凍結受理分をハッシュ照合で飛ばす。資源上限は -j1 -M3350、厳格22秒、独立17秒、共有ロック41秒、待機と計算は別。旧 D8Mixed hSmall/hBig は独立ルートであり再検証していない。

## 最終確認
D8Blocks2232 の RectangularH3.D8Representative.grid_13_38_375_paper2232 : GridSpan 13 38 375 437 は無条件。厳格 3.192秒、独立3.958秒。D8Plateau2232 の RectangularH3.Backwards107.valid_d8_paper2232 は ∀ {a b c : ℕ}, Strict a b c → d8PaperHit2232 a b c → GridSpan a b c (expected a b c)。d8PaperHit2232 は a=13 ∧ b=38 ∧ 369≤c ∧ c≤375。厳格2.796秒、独立3.566秒。両方とも propext, Classical.choice, Quot.sound のみ。独立した累積根への公式cutの検証は担当highへ引き渡した。旧混合経路のhBig/hSmallの作業はこの無条件定理には不要で、再検証しない。
