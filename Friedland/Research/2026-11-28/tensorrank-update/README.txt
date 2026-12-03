2026-11-28 テンソル階数証明の検証パッケージ

1. Arxiv...R1.fixed.lean: 対象H2の部分課題を7x8x8と残りに分ける還元。Prod.mk.injEq.mpを修正。
2. Arxiv...R1.H1.fixed.lean: 7x8x8の448x506接空間について GF(2) の右逆行列証明書を含む。Bool用のXOR記法を修正。
3. verify_tensor_7_28_gf5.py と Tensor_7_28_factors_GF5.json: GF(5) の厳密な列消去で7x28x28（5488行×5670列）の階数5488を再現。要Python3標準ライブラリのみ。
4. Tensor_7_9_standalone.fixed.lean: 7x9x9の有限証明候補。Bool XOR修正。
5. TensorSevenCross.fixed.lean: 7次元2x2ブロックの交差部分の証明候補。Bool XOR修正。
6. TensorSevenEvenRank.lean: 偶数次元の期待階数の増分式のLean証明候補。

確認済み:
- Python検算 7x8x8 / 7x9x9 / CROSS は成功。
- GF(5)上で7x28x28の階数5488/5488（別スクリプトでも確認）。

重要: ここに含むLean候補の修正版は、まだユーザー環境のLeanカーネルでの型検査結果を得ていない。
        対象の無限族全体も未解決。"ACCEPTED" が出るまで「証明済み」として提出しない。

Git Bashで（ダウンロードフォルダにZIPを展開したあと）:
  cd ~/open-math-agents
  bash "$HOME/Downloads/TensorRank_20261128_update/check_local.sh"

これにより還元とH1を順番に検証する。

Pythonの独立検算（およそ40秒、標準ライブラリのみ）:
  cd "$HOME/Downloads/TensorRank_20261128_update"
  python3 -I -X utf8 verify_tensor_7_28_gf5.py
