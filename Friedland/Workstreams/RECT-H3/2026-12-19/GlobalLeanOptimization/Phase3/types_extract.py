"""Deterministic source extraction. Does not run or generate a new Lean proof."""
from pathlib import Path
import subprocess, hashlib, re
root='Friedland/Workstreams/RECT-H3'
repo='https://github.com/miracleyacchi-lab/open-math-research/blob/'
refs=['d367950139538e540e52769a5f49dd9bf3ef0db7','32066b278cf308f941c30ba94b67afad085b5cc6']
spec=[
('LeanLowMemory/ProjectedLift.lean','surjective_of_projected_and_kernel surjective_of_projected_lift lower_block_surjective'),
('LeanLowMemory/ProjectedTangent.lean','grid_of_mod_projected_tangent'),
('LeanLowMemory/SmallModGrid.lean','grid_of_mod_tangent_of_modulus_le grid_of_mod_projected_tangent_of_modulus_le'),
('ExactChart/Checked/CenteredCyclicNumeric.lean','grid_of_numerical_masks'),
('ExactChart/Supplement/Checked/CenteredSeparated.lean','grid_of_separated_numerical'),
('OuterNearReceiverMinor54.lean','lift_normalized_minor'),
('ProjectiveDominantAfterRadials108.lean','projective_record_after_radials_of_P projective_record_after_radials_of_cuts'),
('ProjectiveDescendedContact142.lean','actual_projective_descended_contact_dense142'),
('CoreFanPointwisePhysicalUpper566.lean','physical_pointwise_rank_upper566'),
('HigherSameRealizedCharge143.lean','higher_pointwise_comparison_of_actual_charge143'),
('CoreFanMotionRowRange294.lean','support_rows_in_gale_range294'),
('CoreFanMotionSupportRank297.lean','actual_support_rank297'),
('CoreFanMotionGaleMax351.lean','literal_max_implies_gale_max351'),
('SmallDeficit87.lean','exact_split'),
('PaperOrder126.lean','literal_h3_iff_paperRows literal_child_iff_paperRows'),
('ReferenceExclusionsSlim136.lean','reference_h3_iff_child_slim136')]
paths={}
for ref in refs:
 data=subprocess.check_output(['git','ls-tree','-r','--name-only',ref,'--',root]).decode().splitlines()
 paths[ref]=data
print('# 第3版：固定ソースから抽出した型（実装していない）')
print('変数・型クラス・namespace/import はリンク先を正とする。新規ビルドなし。')
for part,ns in spec:
 results=[(ref,path) for ref,ps in paths.items() for path in ps if path.endswith(part) and '/Draft/' not in path]
 if not results:
  print(f'\n未配置: {part}');continue
 ref,src=results[0]; blob=subprocess.check_output(['git','rev-parse',ref+':'+src]).decode().strip()
 b=subprocess.check_output(['git','show',ref+':'+src]);s=b.decode()
 print(f'\n## {Path(src).name}\n[固定ソース]({repo+ref+"/"+src}) / blob {blob} / SHA256 {hashlib.sha256(b).hexdigest()}')
 for n in ns.split():
  m=re.search(r'^theorem '+re.escape(n)+r'\b.*?(?=\s*:=\s*(?:by\b|\n))',s,re.M|re.S)
  if m and len(m[0])<9000: print('\n```lean\n'+m[0].rstrip()+'\n```')
  else: print(f'\n{n}：固定ソース参照（ヘッダ抽出を省略）')
