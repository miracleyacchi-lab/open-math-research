# Case 3a 小欠損 D9: 文字どおりの 13×40×391、rank 460

旧 10:30 の chart / colour0 / actual glue をそのまま使用し、新たに colour 1–9 のみを同じ小行列証明で独立に検証する。旧ファイルは再実行しない。進行中の成果も含め、ここでの合格判定は STAMP の K 行、K-SHA256SUMS、各 strict と independent kernel 原ログによる。単にファイルがあるだけでは合格ではない。

- Case3aD9Chart1015.scaled_read は整数証明書の各行と同じ実座標 chart（40 本の実軸＋10 本の補助軸）の一致を証明する。
- 各 Case3aD9Color*Cert1015 は、その chart の文字どおりの 18×18 行列の ℤ 剰余を検査し、mod 101 右逆行列から ℂ での単射性を得る。ZMod から Complex への直接持ち上げはしない。
- Case3aD9Actual1015.grid_13_40_391_of_scaled_1015 は上の単射性を仮定として 23 ブロックを同じ実標点配置に合成する。Case3aD9Joined1031 は 10 件を合成してその仮定を供給する。
- Case3aD9Plateau1031 は同一 rank 460 の区間が正確に 384≤c≤391 であること、および (13,40,c) の区間全体の無条件 GridSpan を証明する。
- OfficialAfterA17FourthAndCase3aD91031 は A17 第4除外後の実在する公式還元を使用し、最新残存域から D9 区間を除く。旧スコープで c=391 が Live/Cap だったことと、除外後も (13,36,360), (13,38,375) が Live/Cap であることを別々に記録する。全 Case 3a、全小欠損、H3 本体の完了ではない。

ソース生成: certificate.json と generate-certificate.py を凍結入力とする。
python3 render-colours.py PREVIOUS_CHART_STAGE NEW_STAGE（NEW_STAGE/src は事前に作成）。データ生成は Lean 証明ではない。
新規の再開: bash replay-colours.sh WORKSPACE NEW_STAGE PREVIOUS_CHART_STAGE Case3aD9Color1Cert1015 ... Case3aD9Color9Cert1015 Case3aD9Joined1031、続けて bash replay-official.sh WORKSPACE NEW_STAGE PREVIOUS_CHART_STAGE。封印済みの exact source/object/log の SHA-256 を検証できる場合は再実行しない。ワークディレクトリの外部依存は DIRECT-INPUT-PINS / A17-FOURTH-INPUT-PINS に列記。
各新規モジュール一件ずつ、同じ共有 flock、Lean v4.33.1、-j1 -M3350 -DwarningAsError=true、MemAvailable 4,450,000 KiB 以上を保つ。
