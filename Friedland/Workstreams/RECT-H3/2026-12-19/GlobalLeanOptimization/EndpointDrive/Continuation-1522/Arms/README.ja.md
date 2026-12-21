# BAND/D8 共通支持腕・BAND標点95の実検証
基準は Continuation-1445、9158e88ab22e4ec03673fe17c48c4d189bab5bbc。旧固定候補の腕は新証人に使用しない。BAND new seed1 NPZ SHA-256 818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd。標点95は donor .inl 0、元 x,y と新 reducedN の順序を保持。H は Mixed/BandMixedData1522 の唯一の実定義を参照する。

GaleSparseArms1522：rank や対核の逆包含を仮定せず、外側を零で延長した実座標から保持セルの腕式を導く。GaleArmFibers1522：同じ行・列に属する辺だけを列挙する場合の厳密な読戻し。漏れ・重複を防ぐため List.Nodup と Finset 等号を明示的に取る。BandArmPhysicalRead1522：実座標の選んだ24腕（両軸の第0腕を除く）を実際の相異なる係数に読み戻す。

未受理単位の入口は replay.sh <既存のLeanワークスペース> <module>。旧の受理済み依存はそのまま使う。共有flock、MemAvailable 4,450,000 KiB、strict 22秒、独立17秒、-j1 -M3350、warningAsError。log/<module>.accepted はソース、olean、strictログ、独立ログのSHA-256。厳格ログに許容公理以外を含む試行は受理しない。

再生成:
1. python generate_band_arm.py 0 0 6（6,12 / 12,18 / 18,24 も同様）。rawX/rawY、保持セル51列、共通Nから816係数の4分割を計算。Nのパックを検証するモジュールは全標点で共用し、反復検証しない。
2. python gen_arm_consumer.py 0 <0..3> は同じ raw A の対正規化を標点に固有なUとHで作る。実際の pivot/free はこの標点の RREF から読み、無条件に先頭24列を仮定しない。
3. BandArmNormMerge01522、BandArmNormPremises01522、BandPhysicalArm951522 の順で実核包含。受理の有無は .accepted に従う。

この1腕が通っても、残る16腕、共通混合単射、標数0の出口が必要であり、BANDのGridSpanや公式除外の合格とはしていない。
