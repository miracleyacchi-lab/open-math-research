<!-- erdos1052-archive-recovery-20261201 -->

## 2026-12-01 自動研究の原本回収と直接的な二源別上界

研究の入口を [diagnostics/erdos1052-research/README.md](erdos1052-research/README.md) に設定し、今後の記録もここから参照する。既存17節以前は保持。原本24 ZIPと、§17以後の未反映12研究記録のREADME/LEDGER_PENDING/取得ログを[回収記録](erdos1052-research/RECOVERY_ARCHIVES_20261201.md) に保存。対象H2変更なし。旧未反映結果を今回の新規発見や新規Lean受理と数えない。

**M（紙上、Matveev入力）**：正a,eのexact balance、完全二源森D2,D5、N2=|D2|,N5=|D5|。T2=5^X/2^Y=(1+2^-a)F2、T5=2^(Y+1)/5^X=(1+5^-e)F5。任意の一源についてb=2又は5, m=a又はe, T=2^u5^v=(1+b^-m)F_N<2、昇順頂点p_j≤b^m+1、F_j=prod_(i≤j)(1+1/p_i)、H_j=Σbit_length(p_i)、U=bit_length(max(1,|u|,|v|))、d=bit_length(2N+4)、D=1+10^12(U+1)+d。MatveevでΛ_j=T/F_j−1>2^[-10^12(U+1)(1+H_j)]、j<NではΛ_j≤(2N+3)/p_(j+1)。従って1+H_j≤D^j、最終Λ_N=b^-mからm<D^(N+1)。既存源予算からB,N≤a（二進）、B,N≤3e（五進）。ell=bit_length(m)とすればD≤2^42(ell+1)。N≤N0ならn=N0+1, E=128n(1+bit_length(n))でm<2^E。ゆえにN2の上界だけからaの上界（e, N5, L,Kの上界不要）、N5の上界だけからeの上界。N2そのものの絶対上界は未証明。N_iは全頂点数、根数・葉数ではない。Matveev入力：DOI 10.1016/j.jnt.2020.05.005 Theorem 2.1、10.1007/s11139-025-01306-0 Theorem 1。

**C**：source_count_matveev_20261201/audit.py実行、既知完全数の3組・6源対照、6744 prefix tail、512 cap-base、9216定数比較、2回JSON一致。厳密有理数・整数のみ。これらはMatveev定理の再証明ではない。**P**：Erdos1052SourceCount.leanの2算術候補、Lean未インストールにつき核未受理・公理監査なし。証明全文・コード・ログは[新研究](erdos1052-research/reports/source_count_matveev_20261201/README.md)。

別チャットのR2修正1a2101e6b3a825c81fa03d9e12a48ce3e400ed95 local accepted報告とその後のpush拒否を照合。取得時公開先頭3fcc99e、親PR #42923 merged、公式CI受理とは区別。原H2、R2両子、全称N2有界は未解決。今後は直接指数・供給・付値収支からN2またはaを抑える機構を探索し、手動側のL,K還元と重複しない。
