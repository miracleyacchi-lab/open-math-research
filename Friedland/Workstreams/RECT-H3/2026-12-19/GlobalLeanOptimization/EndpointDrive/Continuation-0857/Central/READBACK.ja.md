# 中央 X.2 / 第24版 §8.40 の行バンク

- 係数0・1（通常式）を独立に保持し、2・3を零、4を出発係数とし、その後の番号付き係数・境界のつなぎ係数を同じ履歴へ追加する。
- 行位置は構成された prefix 長＋1。nearCoeff_read0857 はその実位置および直前3係数が一つの最終表から読まれることを証明する。局所の別配置を貼らない。
- near_read0857 / near_all_rows0857 は分母を払った多項式恒等式、および零で評価して得る plain/link の両式。εの指数を吸収する非零分母を零で評価する誤りを避ける。
- 保存済み actual_quartic_physical_moments_0245 は元の実接列からの(71)読戻し。hY : ∀ j, P (y (p (basic j))) = ∑ i, basicHorner0203 ... i (s (basic j)) • coeff i.val は真の基礎ラベル上で供給する必要がある。actual_quartic_physical_in_range_0245 が消費する hCancel : ∀ l, (∑ j, W a' j * y (p (basic j)) l) + (∑ j, v j * y (pn j) l) = 0 は全元座標上であり、商の読戻しだけでは足りない。物理式の補償項 ε • ((∑ j, (v j * tilt j g) • P (y (pn j))) ⊗ₜ Q (z (p h))) を上の主成分の高次性で自動的に消したとは扱わない。
- 最終 x2_ordered_physical_minor0453 の eval 0 (d * M.det) ≠ 0 から eval 0 d ≠ 0 が必要。ε^(d+2−j) のような零点で消える因子を一律に d に入れられない。Lは非零点で行ごとの可逆な規格化を行った本物の列から取り、元の列への戻しも行う。補償項・通常式・§8.41–8.43 の真の階数評価で h0 を供給するまでは全 hRead・GridSpan なし。
- 例外 Hall の残りは同一H0・実ロスター上の全 s に対する真の hBox（各 s の実 Δ 予算）。数値表の容量だけから Rank Hall を主張しない。
- §8.42のVandermonde列まで再実装する必要はない。既受理 LongGeometry-0245.tar.gz（5a3d74468aab48433379d3fe5faa12269beed33fc03fa17dfc641ce8013d103f）の segment_coordinates_unique_0245、segment_long_exact_coordinates_0245、colored_segment_fixed_input_0245、segment_rotation_transports_{short,long}_0245 と既受理の long_budget_exact_0330 を実消費する。未供給なのは、それらの入力を同一の near bank と物理標点で供給して全区間の原点階数へ結ぶ部分。
- 原 Geometry/Source/X2QuarticPhysicalCancel0245.lean は未受理候補。必要な入力型は hF : F.ker = Submodule.span ℂ (Set.range (y ∘ pn)) と hW : (∑ j, w j • y (p j)) ∈ F.ker。この F は hY の P と同一と仮定しない。hW を誤って P-kernel から推論しない。
- 今回の受理結果：X2LiteralNearRows0857、X2LiteralNearIndex0857、X2LiteralNearRead0857、X2LiteralNearMatrix0857 の4件は厳格・独立検証・標準3公理を通過。h0・全実hRead、無条件GridSpanと公式除外は今回なし。

## (54) hCancel の最小依存
V24 §7.77印刷頁297–298：Fi = P_(i+1) Yi、Wi = ker Fi。Wi 内の w のみ元接列を θ で割れる。§8.44印刷頁369：Fi の全射性と w∈ker Fi を保てば、Wi の特殊な形を指定できる。Fi の P_(i+1) は受信先 g の P_g とは別。
同時に保存された quartic_owner_compensator0857（ロスター担当）は hNative（実 y を所有者フレームへ戻す）、hIncidence（Next.mkQ.comp F の核）、hNext（実 pn ラベルの全 span）、hW（W所属）を消費して、真の複素数全元座標上の hCancel を供給する。受信先の商でだけ消えることは不十分。今回の near_numbered_owner_kernel0857 の目的は (71) の実番号付き行の同じ Horner 抽出子を W とすること。最終幾何ではこの W の零延長を用い、同じ F の物理交差核に実現する。既受理の arbitrary hY interpolation は指定係数銀行ならどんな y でもよい、という主張ではない。
