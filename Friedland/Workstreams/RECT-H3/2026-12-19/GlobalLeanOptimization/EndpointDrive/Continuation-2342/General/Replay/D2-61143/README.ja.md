# 保存済み (6,11,43) の原データ復元

ここでは既存の証拠を再生成しただけであり、現環境の Lean 受理ではない。
同梱元の旧ディレクトリは固定 c6cab75e84e4975c24e842bc53fe0d92b6df7419 の
Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave8/Finite/Exception/、
QuotientSound.lean のみ同 LeanWave5/Finite/QuotientSound.lean。

このディレクトリから python3 -B mix_render.py 6-11-43 を実行後、
sha256sum -c SHA256SUMS が旧証跡に一致（365,001 バイト、SHA256
329345aac97fd1b46993186c9198e875955ddbf4262829e15a8f04919599044d）。
未復元の上流は QuotientLift、PackedQuotient、FastRows 等。
その依存を正規オブジェクトから優先復元し、旧 OddException.lean の
grid_6_11_43 と同じ grid_of_factored_mix の引数だけを新小型コンシューマに供給する。
他の a≥5 第二欠損の復元はこの1点のためには不要。
