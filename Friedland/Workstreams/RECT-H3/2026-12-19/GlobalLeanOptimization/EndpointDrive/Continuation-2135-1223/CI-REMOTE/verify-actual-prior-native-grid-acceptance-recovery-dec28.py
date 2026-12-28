#!/usr/bin/env python3
"""Read-only exact acceptance evidence for the already checked but unsaved R3 raw.
This validator creates no Lean proof and cannot publish any result."""
import hashlib,re
PRIOR_LOG_SHA='8178250dc2c2af93353553164b3c17ff319572adc3a04ea8bd1fe289d6fc2a40'
PRIOR_RUN=52302167375
PRIOR_JOB=161751481377
PRIOR_SOURCE='a788d755433de1013055460ba8d50fa4b13dd89a'
PRIOR_SCRIPT='034543af0b5640bd1707fb8a831208e50a81374e3f1a920db69b67fa25c0a6b2'
GEN_SHA='303ef595fa47cbfb7a0a9887c952fac2f4be72af0da7db18afc1eb9d38434e57'
ROOTS={'Actual267':'59ce17d97e12ce56dff9bf6db1b753893ee76b68db81ce80eb9af91b8e6fb90d',
'Flex40':'c02239b5c17e2212711fc218056039ff592293f481e20d569dec7a23a1a37c62',
'Latest267':'a126045207392f1021370e6cb29cd80fc088daf18c18db7643b335651e0fa76e',
'TwoLite40':'fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109',
'V24Flux':'61a5b6388a0e1bbc6209a90c74c24c828490c03200f34130dd56c4944bae930c'}
STAGES={
'Flex':{'module':'ActualCommonAnchorNativeFlexGridDec28','raw':'382ab48a68a8d95037f077f90f1d5bc0bd9089679375dc88089daf65bc534c23','old_archive_bytes':902352,'old_archive_sha':'b8013ea9241c022a28406f6309f3ffa3b403eaffb3e8146c4cbac8d480f10dc3','type_marker':'INDEPENDENT_ORIGINAL_FLEX40_EXACT_GRID_TYPE_AND_INTERVAL_PROOF_BODY_MATCH','count':1,'subset':135},
'TwoLite':{'module':'ActualCommonAnchorNativeTwoLiteGridDec28','raw':'a477d8ed02465cf1f456f3cc471e80bde136a1476edd295074afbfc11fcf9b55','old_archive_bytes':1154072,'old_archive_sha':'1b92a450a33e8a2bea7c508903917b76938e9132884fbfc222d470c3b54c3d38','type_marker':'INDEPENDENT_ORIGINAL_TWOLITE40_TWO_EXACT_GRID_TYPES_AND_CANONICAL_ORIGINAL_BODIES_MATCH','count':2,'subset':209},
'Broad':{'module':'ActualCommonAnchorNativeBroadGridDec28','raw':'0761398cc1ce0ed609fadd66dcacc8080c69d911beefceb03d71eb396a466847','old_archive_bytes':1383480,'old_archive_sha':'f63309e74a6c5066f679c01215f05c5f239a6073d8bc59776b263c3851525a22','type_marker':'EXACT_RAW_NATIVE_BROAD_READY_AND_GRID_TYPES_AND_REAL_ORIGINAL_FLUX_RULER_CONSUMPTION','count':2,'subset':232}}
ALLOWED={'propext','Classical.choice','Quot.sound'}
H=lambda b:hashlib.sha256(b).hexdigest()
def verify_prior_log(raw):
 assert H(raw)==PRIOR_LOG_SHA and len(raw)==47888
 s=re.sub(r'\x1b\[[0-9;]*m','',raw.decode('utf-8'))
 assert 'CAPSULE_COMMIT: '+PRIOR_SOURCE in s and 'CAPSULE_SHA: '+PRIOR_SCRIPT in s
 assert 'ACTUAL_NATIVE_ALL_SELECTED 6153 2846429176' in s
 assert 'ACTUAL_STANDARD_ALL_SIX_FACETS 29238 4873' in s
 assert s.count('ACTUAL_NATIVE_ORIGINAL_FACET_EXACT ')==4
 assert all(sha in s for sha in ROOTS.values())
 assert s.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_START')==1
 assert s.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_DONE')==1
 phase=['strict-ActualCommonAnchorGridSingleImportDec28','strict-AuditCommonAnchorStageExactSubsetDec28','strict-AuditActualFlexIntervalReadyToExistingFlex40GridRawDec28R2','strict-AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28','strict-AuditActualBroadUnconditionalReadyAndGridFromNativeFluxRawDec28','stock-kernel-one-native-import-three-physical-consumers','independent-K-latest-cumulative']
 for label in STAGES:phase+=['exact-raw-type-'+label,'exact-cumulative-subset-'+label]
 for name in phase:assert 'ACTUAL_PHASE '+name+' ok True rc 0 reason None' in s,name
 assert 'replaying '+STAGES['Broad']['module'] in s
 axioms={}
 for label,row in STAGES.items():
  m=row['module']
  marker=f"ACTUAL_PHYSICAL_GRID_ACCEPTED {label} {m} {row['raw']} {row['old_archive_bytes']} {row['old_archive_sha']}"
  assert s.count(marker)==1 and row['type_marker'] in s
  assert f"ALL_STAGE_EXACT_TYPES_AND_BODIES_PRESENT_IN_LATEST_CUMULATIVE_INDEPENDENT_K_RAW {row['subset']}; regions=2" in s
  k='ACTUAL_STAGE_ROOTS_STANDARD3 '+m+' '
  assert s.count(k)==1
  prefix=s.split(k,1)[0]
  last=re.findall(r'ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS \[([^\]]*)\]',prefix)[-1]
  ax={x.strip() for x in last.split(',') if x.strip()}
  assert ax<=ALLOWED
  axioms[label]=sorted(ax)
 assert 'ACTUAL_COMMON_ANCHOR_GRID_PROOF_STAGES_FINISHED 3 cut unchanged' in s
 assert 'AssertionError' in s and 'H3_COMMON_GRID_APPEND_ALL_DESTINATIONS_ABSENT' not in s
 return axioms
if __name__=='__main__':
 import sys,json
 from pathlib import Path
 print(json.dumps(verify_prior_log(Path(sys.argv[1]).read_bytes()),sort_keys=True))
