#!/usr/bin/env python3
"""Keep accepted proof bytes; recover exact unaccepted residual/label blocks.

Only source hashes in the latest full verified receipts are eligible. Split
heavy remaining multirow residual checks to singletons proactively. A failed
singleton uses a column partition; v5's unaccepted glues use explicit Fin.ext.
"""
from pathlib import Path
import hashlib,re,runpy,sys
from oom_interval_recovery_v5 import refine_v5,column_row,replace_block,range_parts,NS,sha,DRIVER_SHA
PINS={'20_34': {'SeedGroup15Part2_10OOMV59': 'd5243ffaf1b64f77a26e9c4813edd08cf4d24e5a5c03d58cf0e5a48f43eb9295',
           'SeedGroup15Part2_10OOMV510': '2cef38e6f0a7c1d7c1de7902551f098dd2c4f2870ee11bc6b197c0318dc3a208',
           'SeedGroup15Part2_10OOMV511': '76368191fdfcab6b58227051ed90e2d7bffd5fe2e1162cd7624baab9ebf9e181',
           'SeedGroup15Part2_10OOMV512': 'e60dfb5ce6a00919b2bbace79461a057c6a06534b6606c867116729b83025b85',
           'SeedGroup15Part2_10OOMV513': '14abe62687d19583836e829defc8b8cefb3d9cb552d1839e2c60a3e6d550067c',
           'SeedGroup15Part2_10': 'ebcd331861daac885405a9fc6f2d1e5569270d318eeb69d2a9305754a0a7455d',
           'SeedGroup15Part2_11': '10a9ae460801864266ec56c777bed21e4d714969495e4d3a606ade43be6a1ae1',
           'SeedGroup15Part2_12': '8f042280953a409e1744641f35ea8e166954d937cbb88fb15a332af4c3c9ed47',
           'SeedGroup15Part2_13': 'f3a78cb88fa74a2d280e125c5ec08169994d52060d90e2abadad3321810a31a3',
           'SeedGroup15Part2_14': '6a82047505fd3c167c6e0eb4c3b58bbee8eaa37d08daf2f1bde81f60c9fbe2b6',
           'SeedGroup15Part2_15': '4567a3081eb4c4ca7ba48584eba4797c67ed5b03fe90bf612694cfc46dd822a2',
           'SeedGroup15Part2_16': 'f2de5a8135c66624a3a6f0a37da6d9d0cb890742e04be1c033c8f0d5d4939e1e',
           'SeedGroup15Part2_17': '118282d6c99d6990cac80ac7ca56c9934c4c4c1032a230b630ebb2b7094922d6',
           'SeedGroup15Part2_18': '45b7903703ce84087621a25cc167b2e8a5df8ee67e5be231993ae57bb50e4c4a',
           'SeedGroup15': '3681b64a74ba08b7c6c983c3fe8489edc5d6c29ad2a9619a391150d6d766b011'},
 '21_23': {'SeedGroup1Part2_19': 'c499202d82a8241f2c95041a2761cebcf2f7e6ad3fd53fc701ffb1494f541a85',
           'SeedGroup1Part2_20': '89034055b08056beb7ebb44d5109ee407c69a5f55d56907d7b7b313922345049',
           'SeedGroup1Part2_21': 'db343fb4f7fdc95b19feaa1e590f8c2e1d8d12291f3aecce69e4d43ba030459d',
           'SeedGroup1Part2_22': 'fe5559d97244bf1733cd3d9595cd3cc6ef993ca9bf496430687a00bcf1fee56f',
           'SeedGroup1Part2_23': 'f227ba73855c6b389fc6da03b53b46481e44df6d22e90ee7301248f115f4a931',
           'SeedGroup1Part2_24': 'b1585e1977896368ce1559e3cfdd279c1188ef75f4b2d8da7c3af3947396dc33',
           'SeedGroup1Part2_25': 'a5ec17a5a9cb651b28e6c2780f88094240407428e45828c46a29350db23366a7',
           'SeedGroup1Part2_26': '96e87e2faf1de28d26de85033327623dfe694e78a74dee517a951110a03659f3',
           'SeedGroup1Part2_27': '893e0d1553ead883889e52c18a23fdc2b7ddd86be62e5a3aa769bae626a84ce7',
           'SeedGroup1Part2_28': '477b98d73d882c84faa93191c99745ba1bcbb627ecc4dbc489da2933940b93b5',
           'SeedGroup1': 'f6213e37b1029712ab88e63d9b8e8a6d465693c7292841cdc0c0cb879d834966'},
 '21_26': {'SeedGroup3Part2_14': 'b78020e32652c8bc673c5c864f775a414f591d6c12b4e27c33e87a2004168639',
           'SeedGroup3Part2_15': 'c47fddf0f0e333585fad8f75c0e0a09ff9c4f972b4a46835fbfaae2cb7b79f77',
           'SeedGroup3Part2_16': '37088533e7d831da9dacf7cb980cf817ca3125dd135ca73345f5ea587db1f740',
           'SeedGroup3Part2_17': '8f67da062b896c571681847e299eaf16f8a6515b8e3ed5c7f0f9d3f2edc99ea6',
           'SeedGroup3Part2_18': '5498f42e8ed4f2cd1d00956ee0b9a3e805e00102e1eb76dc8d5b3a71bcc27521',
           'SeedGroup3Part2_19': '1ae725fdc60046bbb8c027f39996718aafc485962581144c56f4a5f5ba2e0474',
           'SeedGroup3Part2_20': '46292c9c94c4ad40c6bbfe669161cd3e7673716bbb0b488e715811895718ab81',
           'SeedGroup3Part2_21': 'ee0ca3f92bf66c5f6ab09a0dcef81e21b266960f6f569a0f5f7f7a8d828eaea3',
           'SeedGroup3Part2_22': '683dc1240c529f29bc1fca0d46eec700adddb0d75773f2e6ffe6b484115f35d0',
           'SeedGroup3Part2_23': 'ed16a1b32fa21a672f7e9b15bbf5c04782609fe9a594a48f30ec11409af3160b',
           'SeedGroup3': 'cf93d918ee3849350eb48b166c7311949d617b1a5f715ae917c1496c2ac5d738'},
 '22_25': {'SeedGroup4Part2_18': 'e4df84909eb848ba7426a6a06a3652b6fb2381f262efc99cf396b6dbcfd339a5',
           'SeedGroup4Part2_19': '618d9fc13ccdd749237946f32dff563cc2a209aa155f02b7f12f04d26e897373',
           'SeedGroup4Part2_20': '7e62e6516609b21cb25cda460b2a77c48a725d2fdeddc59b10f91f241249909c',
           'SeedGroup4Part2_21': '63b8aa6bb1ef136265d01b77182772a4c1d8607abc14c2d345f07d4b87416a65',
           'SeedGroup4Part2_22': 'df38504d832271fbccbf3e3b008b5c4568ee3c4b32af04ede3f9b60153965ceb',
           'SeedGroup4Part2_23': 'f0a12148921f61d3ce68631f976f6c239c0419762f670d2f7af515a1a0a8bd2c',
           'SeedGroup4Part2_24': 'a06ade34d271fd145e700be8e701a900fb43313013ad4bd61437f8c3a0763479',
           'SeedGroup4Part2_25': '7b7d22ddb4c77295baf2cc7249c51842f7ea4a3d786ede5b75662a8505c442a1',
           'SeedGroup4Part2_26': 'bbd88029ca335d4b76b30baf809465eddea40fc54d7b214328aed028147cba5d',
           'SeedGroup4Part2_27': '7d82a73d45f5b8ff9b50688969969e7e7560df341be32a2a9fd329f909f8a16b',
           'SeedGroup4Part2_28': '9a0889688a52fba939544b1aa32fee2f06b52acd051648cc3bd53fbe12ac7b09',
           'SeedGroup4Part2_29': '80e0f8dc3c6a0646b54d02bbc65e0fdd73cb1a3ee47bc24778538358cc73026c',
           'SeedGroup4Part2_30': 'b0d50013a1ca962a97cdfe3c3a0f36d3207e9c3393008c05cb00ed2c0b820d5f',
           'SeedGroup4Part2_31': 'cf2d54763b4b4f1096696f864d8c23c5dc48b9bf23f68b32e516203b0edeab5a',
           'SeedGroup4Part2_32': 'ca8009e3cfafc6da5e22dcf86c7c6d7f14d9cb1281bdfcddc93266d29063f024',
           'SeedGroup4Part2_33': '01b2b49bd07fdca0a860dd7da9b952ac31bbf96b8d7a5bc1ffae280955d036b9',
           'SeedGroup4Part2_34': 'de6702077b5e4fe8a9190a808aabbe24cdc1ace960f946b26ce1be54a1fed30a',
           'SeedGroup4': '170fa84534f871929b89d945b5a46ddc8529d2e3a2c3c34fc38e2f0c4cab024a'},
 '22_26': {'SeedGroup13Part2_18OOMV511': 'c2ae929947d3fa500c70c2e5389a4f8e8ae85357eae0b92a35c827be6a872d63',
           'SeedGroup13Part2_18OOMV512': '9c0cf37f8a2aaf5668aa60b3805e18bbba31866679ccf942fdba5ba9f87bf46b',
           'SeedGroup13Part2_18OOMV513': '2c4cc12cf3af1a8eb1f0d8ff09d60fed85f0956718a908d83cf4a1abdf69e18c',
           'SeedGroup13Part2_18OOMV514': '35fc8b63c8a79addd0da887943b622acaffdb28692025a68266f7bd5f898059f',
           'SeedGroup13Part2_18OOMV515': '0212876c10ce01396ef42021bcc7094129b7a2b575ff5d58df7a292e961b264c',
           'SeedGroup13Part2_18OOMV516': '0473404ee27ab0cb000f669d15e3739469678986e0063094256d7199ce546e11',
           'SeedGroup13Part2_18OOMV517': '97342e22ac881da9e2b17d169cf2dde2b039f4da72603cff2a0363fdf80afa66',
           'SeedGroup13Part2_18OOMV518': 'ff4399a168597e10ccc3f93aeb17177b417cf7814c0b4093cfd090cb7c3d1176',
           'SeedGroup13Part2_18OOMV519': '6bbe2f8d806511b8a22cc6c2171350401fab9402d5b587ad93a5649a5137754b',
           'SeedGroup13Part2_18OOMV520': '844cf5cccaed6238335110fe48f20d0549ba1dd9a7ca0ea65051bd78ffcdc5f4',
           'SeedGroup13Part2_18OOMV521': '4f2aeccd9410ffd75542687ea6cc50d45a3b37b92b86789c5de8642461c0f92d',
           'SeedGroup13Part2_18OOMV522': '9ac89c9bd78f04a6af021ae1b616b1a97cbdbb34bfbbb50fe4bca042d69c720b',
           'SeedGroup13Part2_18OOMV523': '0159f3d8bb7b2ec9c851a5010980c422e4660d947d1b2b76cb1d10004e9b819e',
           'SeedGroup13Part2_18OOMV524': 'b5c697da8f119dcab96bd6025b89e923dc69fe4a132d51f2574cd6c2d916e1ff',
           'SeedGroup13Part2_18OOMV525': 'e5676ead33ab951a13b2fc61314dc84bfa6c426f34a719469782569f94504d10',
           'SeedGroup13Part2_18OOMV526': 'ff1a0c080808a9d9aad98f128f31d77b295d4f84b57aca54721314b2b22ba3a6',
           'SeedGroup13Part2_18OOMV527': '895b3fc49fc537cf4ecda7565da9092740623c57f3a621d2a5b7d6b4a9538c47',
           'SeedGroup13Part2_18OOMV528': '53ecd35c19161facae696d0c02f37852d1333e531697046ae19869609b7bbb01',
           'SeedGroup13Part2_18OOMV529': 'a64aa08bbab857875ee842774ba8ca43acd3ba9ba4aceff74e0ef1b385d9dea5',
           'SeedGroup13Part2_18OOMV530': '99223c206af1b9dd977eb3bf0f4c25b6576b4eb6e597ae55865ea22938f85075',
           'SeedGroup13Part2_18OOMV531': '40beda717f740f3606216d749495aa491a752a1fa65819e0b8a7643355488fa9',
           'SeedGroup13Part2_18OOMV532': '9ebbda85b9e07a721d503a2f4cf5f2dc4767766ccbf0e5911a21dfaceebb2b78',
           'SeedGroup13Part2_18OOMV533': 'b6e8e62a44f7831d4268824612bd048f9777c4b10d1e8afa40dd406006577ee9',
           'SeedGroup13Part2_18OOMV534': 'd465236db64618047323b5dbb127e6e025956d4103bf9b319daf17234a0ebcd9',
           'SeedGroup13Part2_18OOMV535': '3070260f72505dbcfc924ffd4929cc94125838a4428e70332dc9b429f0223c0d',
           'SeedGroup13Part2_18OOMV536': 'cac3fb439b40227f286d34f0bf7bdf01a034e91a6f7831140f08d3d898130502',
           'SeedGroup13Part2_18OOMV537': '9ebab70b0fba7ab2ce3a7c8e683886290644012673894ed730f4a04faedaf97e',
           'SeedGroup13Part2_18OOMV538': '827600d2a4c5d16587b44d8cac8295eb172999732d9ccfec831ede96665c850d',
           'SeedGroup13Part2_18OOMV539': '8ca2d65bc5dc2bf0562526867c0a7d72097eb44ddefc4734b70772bafddcb3ee',
           'SeedGroup13Part2_18OOMV540': '11c5d5565ef3d975d7ad6254bf659f3e6226c92a65ab2318cb03abb6ed3476f2',
           'SeedGroup13Part2_18OOMV541': '43e5adc8460a80c296942a02bd5e26d6ed3010e15b63232ee18a2ad15f2dfd25',
           'SeedGroup13Part2_18OOMV542': '61d9be108f0c63655cfc73a0da98fc3007aba3b47fe33e6e54c7cf99dedc0c33',
           'SeedGroup13Part2_18OOMV543': '94e4fd403d9c9ce1d233655652d0c45716ed84656a7f581e4d29825fc1848047',
           'SeedGroup13Part2_18OOMV544': '5b284ecac4a61a77883eb9ce33c1e19c58e92cd846ad58ac918509f74afdb663',
           'SeedGroup13Part2_18OOMV545': '257a024e94b2a959d9aa13c32b74f2614f9a63579f5b15fa4d10f9dbba4c1363',
           'SeedGroup13Part2_18OOMV546': 'b8ee35c3b3a93ccc85ece920ba02af0eb8b12e00ba1c622389da74ba492070bd',
           'SeedGroup13Part2_18OOMV547': 'c0acabf5cff7f50a9da8d599ffaa558bd32fd5fefa354dc5431d746cdffb261e',
           'SeedGroup13Part2_18OOMV548': '306f3aec2cfb69dfd6c4c192b60b1868059d8342807e8cfdb436ceb1c747dbbc',
           'SeedGroup13Part2_18OOMV549': '658e6e32197b81059930b793c9618c6f346334c931cd017911dc9baebe91e7c3',
           'SeedGroup13Part2_18OOMV550': '6692a9e927203d7ebcb9d1b518fc4cb21095a84a01a2d34443d9214218ae8a8d',
           'SeedGroup13Part2_18OOMV551': '963b5d1bbf5824bcf49be153f116a2ed5b87d268a38e42d86e1f0e02ecb7cc70',
           'SeedGroup13Part2_18OOMV552': 'e5e39c042fe78066898c1378f1ef8c5a107aae3d67929e14882a7eca0b2a9d81',
           'SeedGroup13Part2_18OOMV553': '002c371283f86756770a45f560e832bddcfb626187723047aec7a19130dd3e46',
           'SeedGroup13Part2_18OOMV554': '959fa747ec5c0b0425cd7df92ab34c8d0ef1b37f72740623b77869789f7b7195',
           'SeedGroup13Part2_18OOMV555': '4089f5f840469bbbc627392524c7dd44d3972cd5cac6882e233689208aa317db',
           'SeedGroup13Part2_18OOMV556': 'b6a0c81b11ecbfb255ee06d879df2d3f597a4171caa03565e1eee1543ecfd68b',
           'SeedGroup13Part2_18OOMV557': '3916a3d5f86e9f30123defaeb42784312de99f58877ca7834d98e2fb30e145b0',
           'SeedGroup13Part2_18OOMV558': 'ff36db5da130030fc28895d53461252116ee96210d37bf84e9fcb653aa588789',
           'SeedGroup13Part2_18OOMV559': '5a0985dad2ec8a733af2242a66c0665dcfffbf7d558959a7427bd736872a2240',
           'SeedGroup13Part2_18OOMV560': '9677de0d78b20049fa4fba90b90019b3ec80346c26a74be044024c41fdc2c00d',
           'SeedGroup13Part2_18OOMV561': '05957a71491a018c80afb50d61d353bd7c96ebf4213b865dbd513a6bba22f4be',
           'SeedGroup13Part2_18OOMV562': 'a28ddf76d446590c7590c9739653a1f1354f1d9a126d7d5aa452f17a7d7771f7',
           'SeedGroup13Part2_18OOMV563': '6677754a938efa13d35ce22b2c971dfe10e619d1778be6e07077516edf3a3a32',
           'SeedGroup13Part2_18OOMV564': '3d0b81e1f9989d935be296d54858eb03320c9e14d2f3ce793ef47b1d8a7798e6',
           'SeedGroup13Part2_18OOMV565': '6eb060ecc913e62719ecf27ab6aad4cbca3c98c442fb91137404b9779ed40b3d',
           'SeedGroup13Part2_18OOMV566': 'ad219d3a0b08854cde72e38ea70cf2294da70b435211bd12493920374bf0c6f4',
           'SeedGroup13Part2_18OOMV567': 'c92c751ec9dfed6839801d345d4f9f1d10d75bbaad035df3bd0636f879b49af4',
           'SeedGroup13Part2_18OOMV568': 'e82093481e972010f066eeabb45673b0d3017b22f554d3b901f1376ad917ace4',
           'SeedGroup13Part2_18OOMV569': '1d4190aed97ff18527441c8150963f3cbdbfdc3330e3846aa47e6af850b752b4',
           'SeedGroup13Part2_18OOMV570': '6f18c5f6364ad436e1b55c9a0e0765061775f4935844ed53bd72ff56bcc73fb7',
           'SeedGroup13Part2_18OOMV571': '2beeccf33ed80948474ea3e9c33b33ed57fc4c10c3933f5ad74529a40b97b55c',
           'SeedGroup13Part2_18OOMV572': 'd8b1a4c2cb79ca6e9580a76e39aba013c5c25786f7a5c35e127138c82ed4c243',
           'SeedGroup13Part2_18OOMV573': '6bea701978e246fc27759ee13879f81efab788403b8a64e4de5569ad65868098',
           'SeedGroup13Part2_18OOMV574': '973e45b63c2a2c0158e60a149b5d59eb44ba69ce11a10c972627ccf9ed8e866c',
           'SeedGroup13Part2_18OOMV575': '7c039b16fa6e23db1704956475d2015978d4327118e6a357056c3cfe5b3d3429',
           'SeedGroup13Part2_18OOMV576': 'a12cbe2dc8fab5a8b0c840aa3df3d8a4843d418bfa116456996c4fc540286722',
           'SeedGroup13Part2_18OOMV577': '256d1e0ea541c33c0ca1fcc4c6d030b847b0fec588ce6b33dcd209342ec0635c',
           'SeedGroup13Part2_18OOMV578': '09eacb4bcaa26aa94193115f1331305dcd324e270f005abb61502086dedf5913',
           'SeedGroup13Part2_18OOMV579': '28d47429d271437e317d0a6fc783109cd4670cbc6c71238ae5d510645a4b757e',
           'SeedGroup13Part2_18OOMV580': '0dfc8a8a984c32969389731fd86d69477abc31046d5fbab1d3e006d47f36d8ba',
           'SeedGroup13Part2_18': 'bb9ee91ecbc797ba7fbb8b15f6a6e8f5951a16265f3e14d95ac35a82b62cdce1',
           'SeedGroup13Part2_19': '86338194897009830ae3a36c33b76fb107e58f4b4f2d61d29d1943e5b71abca2',
           'SeedGroup13Part2_20': '9569c703bf48c74fd86703c1e8a4d21eaaf04076b01ce568bc58d26dca33bf31',
           'SeedGroup13Part2_21': '78f3ca022aac67bf3744f81601344c43dc85f81033eeb522ab37c89044c36194',
           'SeedGroup13Part2_22': '56aef1a45f5f326051deb1010cb979cc98c999e706a01ede97f62ef6e8cb2283',
           'SeedGroup13Part2_23': 'bdf379da3ee5b6d84632e6f4eed5bfe3c84afe4c1149015e2ac6f69ecaf6b7c0',
           'SeedGroup13Part2_24': '0789c4fe3adf4db3584ffc59a1dea9ab9742549c12fb91d35e59de0376fc1775',
           'SeedGroup13Part2_25': '680e35e7deb9438734e4d803f7f85c54f147e487512e2e24ccc273c29ffede31',
           'SeedGroup13Part2_26': '2198dbedf6652fdc05f02d148210d51e2f31e6392028654575564e3afc8a13da',
           'SeedGroup13Part2_27': '2abb9f20add1d1c36138e8277fb218043d0b4534630aac392bf17410c7b0649b',
           'SeedGroup13Part2_28': '2fe1ee2defdbdc84de28b247c98fc4d6e94ad43c6f55f5ad806a0bacc30572c8',
           'SeedGroup13Part2_29': '4c12a473e4ea21c288ec0ad2f058e1160cfe3f5776bfdcc080ba1468d1e3b1d8',
           'SeedGroup13Part2_30': '73feee32c18914f5ea67c19591ef703fbd4860cf5986658bf10d7cff003a8c1f',
           'SeedGroup13Part2_31': 'f887ddd4a49ed721f237063f30179e5dcdb2afaaf31e2a415595a4f97455df46',
           'SeedGroup13Part2_32': '6507416c81f7a3b7a4f0357602fc61404414c88fb3792f921a61c4673c71b100',
           'SeedGroup13Part2_33': '36d34d11545025c4c6b14994c33436e36dd4a243e2f85f00a2f782a664188eff',
           'SeedGroup13Part2_34': 'd05121c9e0582a06162079622199cf191616bbb40e98a9237b9a968a7b6c0bd4',
           'SeedGroup13': 'a591f621bb9dfa634ee98e16f4eec95921bc756e7520590cb7186a4eb0653375'},
 '23_23': {'SeedGroup6Part2_24OOMV44': '4d6e1879b53aa69ab203d3a6d7114f3d10fa15c781677745a4a1fb2dc31ef7d1',
           'SeedGroup6Part2_24OOMV45OOMV50': '06a1c342a30b989af84b16126c9e8b5b8b9dea80f54f311d6edd66e41b43eed9',
           'SeedGroup6Part2_24OOMV45OOMV51': '41e26757352a468e22e22f5436c91fa677ae6bd28c70745d142894711589beac',
           'SeedGroup6Part2_24OOMV45OOMV52': '8604343e3b5818c4ca04f255ab619996d86f8b1e5c959c1c2f81e855b8a7f68d',
           'SeedGroup6Part2_24OOMV45OOMV53': '32ef6ba3034daa98db4658829090a83b19427af252df94f6ae1282ab791e564d',
           'SeedGroup6Part2_24OOMV45OOMV54': 'eaccc220871d79aea0f985987426494f7505ca55be1c632f650c11d5e9b56c22',
           'SeedGroup6Part2_24OOMV45OOMV55': '10a26eec53d0ee00ef7c3ebf611b1f1e2be276479ea5e073d3c57a226365cab8',
           'SeedGroup6Part2_24OOMV45OOMV56': '13266cc88cc90733c548585b8f9f4b01c0d39702bfa4053e396ae3fe4dd781f8',
           'SeedGroup6Part2_24OOMV45OOMV57': '02431bd479602ef74ff1e5b131497119078864c066e9172529efa42449631b09',
           'SeedGroup6Part2_24OOMV45OOMV58': '4025718b60715cf3a59456e6cbcfe63d479d73a8a6436094ae38d235403021a8',
           'SeedGroup6Part2_24OOMV45OOMV59': '5c13762bd79ce450ba82d1d129a4813a79f3189d22b3501574adf9561ae9296d',
           'SeedGroup6Part2_24OOMV45': 'f0a91829c68c71b3d211b92b75ade27dfa8354c2783d42ec3d24a69297985b64',
           'SeedGroup6Part2_24OOMV46': 'b9babe9ffc3e8fd27b1ffa600aeb7cbd868d82c01632f90bd6be1a481b5b9e94',
           'SeedGroup6Part2_24OOMV47OOMV50': 'b3c99c07811869764f9967b321551d32f3f14d3b8dbcf9359536220e39d53ab2',
           'SeedGroup6Part2_24OOMV47OOMV51': '8cfe9f787499be48f403edca9b13d25342367c02b393126a30d8ebb40199bdd4',
           'SeedGroup6Part2_24OOMV47OOMV52': '5553641707f0c101f33516ceb916e028157523b72d4e85cbfac5facece2e59a2',
           'SeedGroup6Part2_24OOMV47OOMV53': '2848a75402ae5af8eb180461c967b5169ddeec3e3ed0d33bcf6a00337d142192',
           'SeedGroup6Part2_24OOMV47OOMV54': 'a57104d50c39a8b32535310c4307e262d3ea822e05e54da7920296f16327c8cd',
           'SeedGroup6Part2_24OOMV47OOMV55': 'f4748864dd3568a0119c134ff61e2c47ebfaa0065ad2940fc9494c160ab3a1ed',
           'SeedGroup6Part2_24OOMV47OOMV56': '0d3cc3f87d6b850ed5de686b67811891303d4027cccd1dbb4187f9d0342face9',
           'SeedGroup6Part2_24OOMV47OOMV57': '0c90add771e3db79dd8fec23c995579f627810a2f4a18bd6d2aff5013d2474c5',
           'SeedGroup6Part2_24OOMV47OOMV58': '8271760a50f726fac1093944d2f618e25df8e45ae2629a45e81904c13b1b3bb2',
           'SeedGroup6Part2_24OOMV47OOMV59': '89069ef4b5c043ef6de74d797ff3eb143889a56072435aeab413c00f33cb7bb7',
           'SeedGroup6Part2_24OOMV47': '3ef4008224db6d27a7f360c3ce123d6c53cef59eaa689553c80d46fdafd3f0df',
           'SeedGroup6Part2_24OOMV48OOMV50': '0992a9de451adac91f7bb2e819a168493f360170de79be214be79aa7c2651650',
           'SeedGroup6Part2_24OOMV48OOMV51': '6a4d1b22a2629922dc9d25d79ecf266a40dd1a810c47887077eb29a5b605df92',
           'SeedGroup6Part2_24OOMV48OOMV52': '7f369e3f89f4852f506c7eeca6524ab76083ea2ac38221a1841384cd9df1be72',
           'SeedGroup6Part2_24OOMV48OOMV53': '5ab14541c4c79ec096d3b0f1eadf086be7bce67ffcc42f1fc5289bef9ee2c4a9',
           'SeedGroup6Part2_24OOMV48OOMV54': 'f08b47413125450e4928691c1f73ae8a27aafbbcf80bc77e9034bc29d8e877cc',
           'SeedGroup6Part2_24OOMV48OOMV55': 'e358f0cbcb080f4662656a1438ff74be8e19fc289c5bc1776716ab212b05efc0',
           'SeedGroup6Part2_24OOMV48OOMV56': '00d4f62d7cb88c74a54e36731399bd25e485059907eac0a13ff9a2c84f2921a8',
           'SeedGroup6Part2_24OOMV48OOMV57': 'd7bfaa68b0260c9fabc109ed96de3a5ab7edb295b8a4f9e5d1cda9efb2c16ded',
           'SeedGroup6Part2_24OOMV48OOMV58': 'e6512b317ac418be5f49dad8a8c4f0f131593554c5078bdc954186f5748f36d4',
           'SeedGroup6Part2_24OOMV48OOMV59': '976df2128f7315d6712fdb15b4dc94326474722074086e374a419ad049d77ee4',
           'SeedGroup6Part2_24OOMV48': '9ca05f929d90a3193af377bb82e5feadb8a3b07890603f2e2dad0c38aecfc9f3',
           'SeedGroup6Part2_24OOMV49': 'a793bb8ceeb307c68dbac273c619f1e89d50cdbce37cc73bb006f3652456211a',
           'SeedGroup6Part2_24': '25fa30f9344fbb17ffecce7121556dcd08ee81ee09611ae754a3e61ceeda502b',
           'SeedGroup6Part2_25': '0957e31bc537d76c7a13812bbe116aab17ec2a3ec78a7f7be3cbbde9ff886260',
           'SeedGroup6Part2_26': '2983a50811699fbf988ae9f55a125a3d21a3caa7bb26dad2459db09317c3ec8a',
           'SeedGroup6Part2_27': '8427f851f9d6625ca21297abf57d1e7e8dc451aa1bbcda405d8a787a58065ee3',
           'SeedGroup6Part2_28': 'ed6a4099e3de4619607a3bc0f344bafb327ae8471941c09754efe0e738a7f735',
           'SeedGroup6Part2_29': 'c1bdbcedf4624c8e36d08776b19ed34ff3cfc7c0e54f5d938d443f938066ca49',
           'SeedGroup6Part2_30': '7f1df735668b24794ca96ffb037a31a83acb2bcd4ab3ed705d77600cb932dd07',
           'SeedGroup6Part2_31': '3f1ca91993cc852ba157364d7b0f8d226b3822793b171cc7401fc2a90e3a1e4f',
           'SeedGroup6Part2_32': '80d60baaf8d2cfff2fa0213ec4ce7c7b5be7bb6ec6b01a9051ca168c3b0faef0',
           'SeedGroup6Part2_33': '5d82b99411a10dcce860085b1df13ec4015590629f077862b7ec13fbd39e7d6e',
           'SeedGroup6Part2_34': 'd45f543b952da925501e71d7daec68a5b83efa954624c29bdc81f6dbe60dc113',
           'SeedGroup6Part2_35': '26a584a93f63f6ac136616bf1c70cb8bc1d4e1f481b58d3738d736fc9d339eb0',
           'SeedGroup6Part2_36': 'd89f82148d773d5511da652a5b29e00158337f9ebd25f6ed5b7296c4d5f6b145',
           'SeedGroup6Part2_37': '7bee385470c3bf6558e7d82efdbd8368a6f8b36734d1502f2f67e3a1cf5151fe',
           'SeedGroup6Part2_38': 'f9faf12fa2e82c0eb0419611817c3b7ca74e7eb5289f5b07ed0f6386888bf968',
           'SeedGroup6Part2_39': '5d4a2fc26c22334a192026f901401acb2c113cebf46851a80349724b9e4fd63f',
           'SeedGroup6Part2_40': 'd414c129c91f1ba6f707b1b1e4ab72fe8e181aed101af7e68a9c6f9e1dd9f671',
           'SeedGroup6Part2_41': '2f355c36f470910d35a13828c60bba1396ee52442beb33c7b52209a9745041db',
           'SeedGroup6Part2_42': '568ca6c3cf20bd9e66deeb212d52908b91ed0f614755186f363c4c9859e7902d',
           'SeedGroup6Part2_43': '51dbd897492130afc374ac7c7ac24c00b7c4225c65d4192c043e0f9376d402fd',
           'SeedGroup6Part2_44': '5715fea115763c34dc2cf78bcc8b5215ff0269c326bcf9d645b43959c7a217ee',
           'SeedGroup6Part2_45': '74d7690d81e7fa654ce1d96e036d86deef567b8eb7c63cb7bdf57fe4347f75fc',
           'SeedGroup6Part2_46': 'ad6c6a36b81a83a66a5fb9179300e7887ffcb09cc46a08869c1ec9391fbc3746',
           'SeedGroup6': '77908107032e9828a131b56c8db1277b63780ff6a93b49d854b7ea58d5ff95a9'},
 '23_24': {'SeedGroup2Part2_2': 'cadafc4f8dacd973ea7d07f11c70ace9333016f914eaabd4a7d1e3ca26ac19c8',
           'SeedGroup2Part2_3': 'fd6c5be7f8abf770daf52ec20e067e582ac2ac723c659f5cc8223ede5c9c051c',
           'SeedGroup2Part2_4': '924e34db515c3ad9853b9761abbc04f40ec30d4e994408a113b02b8bfff0e545',
           'SeedGroup2Part2_5': '3f383ca7dcd52decb80422ba85892c110875fb6ded58baba28b35531b4e2a11f',
           'SeedGroup2Part2_6': '21888ab63066415442cf83fab46339923eba0126aadaadbe2954c1bed5a734d4',
           'SeedGroup2Part2_7': '5faa7a5584e65b6f122c917b84dee80867b26047e08bb02221ba01dfaf94f203',
           'SeedGroup2Part2_8': 'bf722f2be169739f67cbed99a2008190bca07caaa1547a2ae68de02912c089b1',
           'SeedGroup2Part2_9': '59658b5275340d2435af060ec274e44a2df08de93a4d60b583dc644c29de0f63',
           'SeedGroup2Part2_10': '2c880ff7a8aa42c667e555fe1927b14cb7588c0ddb6307d6890b94acd57f23e2',
           'SeedGroup2Part2_11': '9794fea3f6dafc4bb36513041d445044485c3a6b39ceba88ac23bb04fdbe95a9',
           'SeedGroup2Part2_12': '45dced74ebfe9412f7e9e73c44997c89bdb97af412527486943ea2e3f1234770',
           'SeedGroup2Part2_13': '60d0ed8a01f89224531a5f6ee03137da4069ade9ba426195613a1d696d02c885',
           'SeedGroup2Part2_14': '7d5fbb706b20dbbf1c09679088b67fa74bff836d0789f38224d03410cca18854',
           'SeedGroup2Part2_15': 'cb40526a4a5fba184d79c5f7bdbf16233ec8d9c2357aa49df12044136a6dfbf0',
           'SeedGroup2Part2_16': 'a35c9404f915afb64ca019b224823f34270debb68d3f995b6f2afbb7783f25f4',
           'SeedGroup2Part2_17': '734046dd6394fac6df983ad2a02c32d4daaa2d22fc1e775a03b1a6af137c5b02',
           'SeedGroup2Part2_18': '22e0db28a95502bb48dee8ee8ea1a0d2fab83240c08ef3ce3bf3c8cff84b1a14',
           'SeedGroup2Part2_19': '0f05a95f15fdaded34526b985507f29b8ae1207820ba39805d7697701632d258',
           'SeedGroup2Part2_20': '91b422676e07a93eb07b0c13ad3c4e75b3e048d466fddf6e6ab2ceb4af1ab8ca',
           'SeedGroup2Part2_21': 'bccc952e5b201e1d313dbb4225ffec4a34d1b542f8c8cba9be06b8c9f8ed8c9a',
           'SeedGroup2Part2_22': '10925fc39f351f3d27b17fee7bb7bccdf31e19fddb37cdc849486635a5c8351d',
           'SeedGroup2Part2_23': '88d24e503f38bd0db64a037bfe100daa9fbf917569a7c92f5bedd3001e0b9317',
           'SeedGroup2Part2_24': 'efff15ec83488a9a7be92dd40c7a9d70661515837db3fe1e12840c7892084666',
           'SeedGroup2Part2_25': 'd67c18c4ac38fd70cb65ed878fb1275332994d2ecea8396f5bb7dab4ce513b46',
           'SeedGroup2Part2_26': '5fe808a4932918e724a1d8c2f5d50926552cef08bba1cf63df9887892b4fb31b',
           'SeedGroup2Part2_27': 'eb1d8dcfe5110e6853ee0e520ab7430e5de86328695b8df46f4c3aa30d6fed1c',
           'SeedGroup2Part2_28': 'cec472ad1caae9c96f897c6c0451da453b56ee4089cdcf94f8e7c843e6bbe4ca',
           'SeedGroup2Part2_29': 'ca84523ba6f59057d8a35bb1dab752c5f96e5c28c0f1ac803c0d61b229aceba6',
           'SeedGroup2Part2_30': '858ed50eccbf1546172d4ae1325744a19a7318a04ed9bf35633f64e2b09d317c',
           'SeedGroup2Part2_31': '2b2255dd8980f5f92964534761be48a2733ea32973c6071735b7a94002795ec7',
           'SeedGroup2Part2_32': '683e77df298a932557a470fab308dc84e7e74219db0a18f82cd01d7c2d20087e',
           'SeedGroup2Part2_33': '89499e044507795c2a925e30afdceef2b0eb3ca778ec7c2e92f1b40c9f8ffec3',
           'SeedGroup2Part2_34': '162feb0f88497a056da21b914f07762af7179eabd0efb647edf43d9a06c60805',
           'SeedGroup2Part2_35': 'ae50a031b0b17f1ca5f63b1721035a40c61fcad91efcaf88e2f06fb67b0c4db5',
           'SeedGroup2Part2_36': '0cb336dd6b1d6f0a361b2ef4598bbc18d9efd08c68f1d826fb205cb1f66ff3e4',
           'SeedGroup2Part2_37': '921568ee21f8ab2b901d3082c58feed99579dcdbdcee7d6e273c1b00c1757787',
           'SeedGroup2Part2_38': '1b1a9dde110a1aa15fcbb718a7070a234297a8a768b5ed6b39424b0cb8130161',
           'SeedGroup2Part2_39': 'c076a74d2cbc063eec3a33bee81b5cd67ce17b1e8204b3919491f70a6df08152',
           'SeedGroup2Part2_40': 'ebfbeb2eba53b041495a2dfc3b9dd95016cb36f5d90003121fea6f97571c5811',
           'SeedGroup2Part2_41': '802f036f26a62b6566c1e04e38cc9324ad7de662c53e1401d599b00fc470d9d0',
           'SeedGroup2Part2_42': '7bf58baf7238c2aac2a3d998d284cde05fa140d4c7a3ccc94eb2eab1f2c15682',
           'SeedGroup2Part2_43': 'd69e5721ba7e812a1f7eef7b5335116674b57bddb84ef9356801d11a615102d2',
           'SeedGroup2': 'ae8f475848019b7bdc05138e77112569dd8013520423bde053573e0d936aeb4a'},
 '23_26': {'SeedGroup0Part2_21': 'e47ae71bc5b68ebc113689d01aaad0e99332fd26ce8d01ef0c05136e2b7647d1',
           'SeedGroup0Part2_22': '8c6260ad7dfeb05b550b485af5755f2fa0964a4f6ecb3971211defb80f7bb75e',
           'SeedGroup0Part2_23': '82c44e9d2183b3bdd3312a082419950d350c907ad5d384369d20b224b785da6c',
           'SeedGroup0Part2_24': '1449411f20458dc34c22d149be6f966ff0ad0eb7e255acaa89a12eb252e44b54',
           'SeedGroup0Part2_25': '5cd25da0f88145b6335c98aead498c924aa4dde80068b5c7104ca05375e1aa6c',
           'SeedGroup0Part2_26': '6cc154dd6d27e947d6f59f541d68a09ba34995e72d40f91d1ba36da6ffa3db90',
           'SeedGroup0Part2_27': '43ea89f4772738e24ea2fa6f8ff8cd559f360e553aa4ab1bf7b81bcd6a0eb0c9',
           'SeedGroup0Part2_28': '8088783d543467a3d9078382db30b126a7730f01f0bf533a0f86121e6234a671',
           'SeedGroup0Part2_29': '965b89646424ba878062baa7d50c68cf7e8d37cd889b7ec4087c0634ae0b1b6b',
           'SeedGroup0Part2_30': 'ee899e2effb72f755b09ea1bc3a70abff37f4902eeda038e06be76e862a8524f',
           'SeedGroup0Part2_31': '85218f0e26a466a25875aa76041dc0539ec953dcafb72089f139d0271b26f91f',
           'SeedGroup0Part2_32': '1129a07ff05c5439a4f03c77bbafc5125e09135afea2d2764c27afa62a512b1f',
           'SeedGroup0Part2_33': 'd215e3420a3e88e7f21c1c2c544ddf685ffcd5f00054a7c03a0f59e31b02df23',
           'SeedGroup0Part2_34': 'fb971788be450456ff1afd91b543239e5d395016ec89eb625789c88359364ad2',
           'SeedGroup0Part2_35': '2819fb39899cb8c4173aef72025c6283b29ffa1a963ecbac0e0ef35ff7954b07',
           'SeedGroup0Part2_36': '480e5e7688b3754aa181fea3b551bcdec0f646ac340724ca4ae75e47f9f6df77',
           'SeedGroup0Part2_37': 'cc3ccb769bd9a6306ebd408e74e8318e1e759e33ae1ea6074d1bf7bcf8237d1b',
           'SeedGroup0Part2_38': 'ef968cd3f90e57b0ded68d95715672eb131e8a7cee9fb8b3dac1c8e9f416f1fe',
           'SeedGroup0Part2_39': '0f66b79e6a51e4b95d5f6955cd2cce9f73425025ef9ab5959301156c4b32bf16',
           'SeedGroup0': '82f835dd4f2de385a7a4131c01ffa576ddffd0e9daa5c3eafcbe5b984b3e7557'}}

DIRECT=re.compile(r'^theorem (matchResidual(?:OOM|V5)?From\d+Len\d+) : '+re.escape(NS)+
 r'\.holds matchResidualRow (\d+) (\d+) \(by decide\) := by\n  unfold '+
 re.escape(NS)+r'\.holds matchResidualRow\n  decide \+kernel\n',re.M)
LABEL_CASE='23_24'
LABEL_TARGET='SeedGroup2Part2_2'
NESTED={'20_34':{'SeedGroup15Part2_10OOMV59'}}
GLUE=re.compile(r'(?m)^    Fin\.ext \(by simp \[hj\]\)$')
GLUE_ROW=re.compile(r'(?m)^  have hi : \(⟨(\d+)\+j\.val, by omega⟩ : Fin \d+\) = ⟨\1, by decide⟩ :=\n    Fin\.ext \(by simp \[hj\]\)$')

def fix_glue(raw):
    def sub(m):
        row=m.group(1)
        return m.group(0).replace('Fin.ext (by simp [hj])',
          f'Fin.ext ((congrArg (fun x : Nat => {row}+x) hj).trans (Nat.add_zero {row}))')
    out,count=GLUE_ROW.subn(sub,raw)
    assert count==len(GLUE.findall(raw)) and count>0
    return out,count

def cell_body(files,case):
    marker=re.compile(r'^def matchResidualRow \(i:Fin (\d+)\) : Prop :=\n  ∀ \(t:Fin 1\) \(z:Fin (\d+)\), ',re.M)
    found=[(s,h) for s in files.values() for h in marker.finditer(s)]
    assert len(found)==1
    src,h=found[0];n,m=map(int,h.groups())
    body=re.split(r'(?m)^(theorem |end )',src[h.end():],maxsplit=1)[0]
    expect=f'''let l:=(idx z).1
    (entry ((W{case}.R t)[i.val]?.getD 0) z.val +
       entry ((blocky t l)[i.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((dS t)[i.val]?.getD 0) (crCode (l,dU l (idx z).2)).val
'''
    assert body==expect
    return n,m,body

def label_refine(files,case,target):
    raw=files[target];n=1176
    footer=f'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{case}\nend\n'
    orig=f'theorem labels : (fun z=>(idx z).1)=W{case}.label := by\n  have h:∀ z,(idx z).1=W{case}.label z:=by decide +kernel\n  exact funext h\n\n'
    assert raw.count(orig)==1 and raw.endswith(footer)
    head,tail=raw.split(orig,1);rem=tail[:-len(footer)]
    assert rem.startswith('def matchPivotRow ')
    leaves,joins,root,bounds=range_parts('labelRangeV6Row','labelRangeV6',0,n,16)
    pieces=[f'def labelRangeV6Row (z : Fin {n}) : Prop := (idx z).1 = W{case}.label z\n']+leaves+[joins+
       f'theorem labels : (fun z=>(idx z).1)=W{case}.label := by\n  exact funext ({NS}.close labelRangeV6Row (by decide) {root})\n',rem]
    return replace_block(files,target,head,footer,pieces,'OOMV6')

def refine_new_v6(files,case,*,selected=None):
    pins=PINS.get(case,{})
    if selected is not None:
        assert set(selected)<=set(pins);pins={n:pins[n] for n in selected}
    if not pins:return files,{}
    # All eligible inputs are checked against latest receipt before any edits.
    for n,pin in pins.items():assert sha(files[n])==pin,(case,n)
    out=files;meta={}
    cols=cell_body(files,case) if set(pins)&NESTED.get(case,set()) else None
    for target,pin in pins.items():
        raw=out[target]
        if GLUE.search(raw):
            assert case in {'22_26','23_23'}
            fixed,count=fix_glue(raw)
            out=dict(out);out[target]=fixed
            meta[target]={'source_sha256':pin,'glue_repairs':count,'names':[target]}
            continue
        if case==LABEL_CASE and target==LABEL_TARGET:
            out,names=label_refine(out,case,target)
            meta[target]={'source_sha256':pin,'names':names,'label_domain':1176}
            continue
        nested=target in NESTED.get(case,set())
        found=[h for h in DIRECT.finditer(raw) if nested or int(h.group(3))>1]
        if not found:continue
        footer=f'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{case}\nend\n'
        assert raw.endswith(footer)
        first=re.search(r'(?m)^(?:def|theorem) ',raw);assert first
        head=raw[:first.start()];body=raw[first.start():-len(footer)]
        pieces=[];pos=0;ranges=[];col_bounds={}
        for h in DIRECT.finditer(body):
            name,s,n=h.groups();s,n=int(s),int(n)
            if not nested and n==1:continue
            if h.start()>pos:pieces.append(body[pos:h.start()])
            leaves,joins,root,bounds=range_parts('matchResidualRow','matchResidualV6',s,n,1,name)
            assert root==name;ranges.extend(bounds)
            if nested:
                assert n==1 and cols
                for (row,count),leaf in zip(bounds,leaves,strict=True):
                    assert count==1
                    outer=re.match(r'theorem (\w+)',leaf).group(1)
                    new,b=column_row(row,*cols,outer)
                    new[-1],num=fix_glue(new[-1]);assert num==1
                    pieces+=new;col_bounds[row]=b
            else:pieces+=leaves
            if joins:pieces.append(joins)
            pos=h.end()
        assert ranges,target
        if pos<len(body):pieces.append(body[pos:])
        out,names=replace_block(out,target,head,footer,pieces,'OOMV6')
        meta[target]={'source_sha256':pin,'names':names,'row_ranges':ranges,'column_ranges':col_bounds}
    assert all(out[n]==s for n,s in files.items() if n not in meta)
    return out,meta

def refine_v6(files,chunks,case):
    files,chunks=refine_v5(files,chunks,case)
    out,meta=refine_new_v6(files,case)
    return out,{'original_chunks':chunks,'v6':meta}
def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes();assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom oom_interval_recovery_v6 import refine_v6',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v6(files,chunks,k)',
    }
    for a,b in anchors.items():assert s.count(a)==1,a;s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver_v6.py';compile(s,str(dst),'exec');assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name='__main__')
    finally:dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__;main()
