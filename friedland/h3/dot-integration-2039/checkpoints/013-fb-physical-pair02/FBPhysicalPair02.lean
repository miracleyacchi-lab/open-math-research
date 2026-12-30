import FBRadixWitness02
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBPhysicalPair02
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
def rawX : Array Nat := #[
  0x4c503831b76db3ebbe290da3a31a890f76160250fbfb391b91f25ea7c0116d,
  0x1f2f86494f72a09ea55b08c7bca4a22c90f7989292a398f54a3e78c47a5a5d5,
  0x62a66cbcfb7d616d6c5e1b16b2c7a66fe5dc0a33cd87c2e22a820c608ac44d,
  0x9ffb8434fd03d25b172f6572374859f15e8ecb3a6b3e60ca209d9d7c99a743,
  0x12f9d593818e8ac41fbaaf2da2cc5cdd16ffe41d1668f148e94a1d2a107cdcc,
  0xee36f151d208606287776516d41451db10a26007bff3440013a9eb31ef14a0,
  0x3bc778880fdadc640c19251d0022619517c9c4a35b8544462d54496d5428a07,
  0x383f254a8bc871867d0819614237c694b5b02f27ecee3422f37b774b36f5956,
  0x8f05543cba826149ad33e37629b4a0a72a08b6dec735cfb57b4d7079a85d17,
  0x2b32411e7e489074a23f49eec895ca68eb3440cd2e1708449dc894e79dc99b5,
  0x3ecb32bd6a1c1a81a4f1c3e0566c9066bc5797cdaabaeace7a876463c4e46f8,
  0x2e7a340fa9bd721d1b03099a1d0189f5a4b168f0b438b352b484637d42db3f,
  0x111c356c2a885ee5991290ed2d4f9f07f142693bde691fe56f5634d6e0e798c,
  0x4730b4d477e554d923d16f0454583da1dffef614a783f86d3556334a17dafa,
  0x3097561202625e474ae9e93e36867fe34a3483644957b210ab15efba39d5bf,
  0x2af5365c3f2f74cdf5876f09c0e0c7903a2d13e552f42f5474e46066c376478,
  0x3e19f23e91f838612d38e856de26539fe416b322268796b961cd71a7c36a066,
  0x242f7f4178702e1ec668a52239614b0cdcf77a87fc0a4af37925a3c5a860ee8,
  0x272e757466959004beadecf861aef63bca03aaef0486e5873fc03284b7dc6b2,
  0x17b1f27fd6dc98e97094f7b68fdcea88d61b455cd82cf601ac22352a484f734,
  0x2c4fbef16c6892480641a32b2665adc559e85bc14a579c538679c700e058257,
  0x9d7dcb6094187b32be51b58ac8abafb8aee8f352eebeae3062a0fb723d19a4,
  0x237bc5e87755af6aa10c4fb727ef4a1be4d8761b6f2c9b7913d53448b5cfe6,
  0x15ac5ca1ad3d28c95681cdc737d53b8b3f0c1896f2a94bc633113193f07dc29,
  0x15e35644e94d884a3acb6c96371d060f33643c92840ec113cba4fde37a70046,
  0x23b44fb781022695f07675325d77a1a5f93b1688f1d3745362937db9e357741,
  0x128a58fe6f0e1272664f7648c13ded1b7626baf0d33181201af9da6ed7c7486,
  0xc87e0aa4a5c238833d3266e22874b1a1ba8cdf4d86061f7dc1b5a59c71eac3,
  0x364892ddd059920ec49133181d415bdb284555535644f6627c9478d926ca3d9,
  0x1c39edbfa44964583979b07a441697940d7d705cd0c3c4703c9677e581c3b9b,
  0x3fcb3755ef8b37fcb26b1d61e82175a0eb118a8d74f848b74f8da0b4f43706,
  0x10ff17e4e15009229cabf58edee6dfc80770ed674f0237d891cd3903e623d23,
  0x2fda2b4c39d7c9e831e12d4d727f7f090f7ccf4a5733467e3f9d0477cc4a75f,
  0x37bc1d6611d67ca7005f0b0a8b2f64a886eb699523f5e1e7158528b624d429,
  0x1ce3daa4df837c29cb423309d8a532de3835e41c24ddc45a6b71069f3cd064a,
  0x8675791156f5d56a77653478feee490f8e4e8093a0419b3efe4214584e8edd,
  0xd76bbccd42a8043d713087f8a8158435f3ad4044a95e8e30284cae848cddbc,
  0x1680d4cd530c49a9fa1f17788701425ae276d66c651b7ca272007f08e9e0049,
  0x15ed1618f1aaf8208f97346e549e59091db66f68594e1d6cf19318e9e8f9403,
  0x67eba56b32ed08dea886e6c16d2e0588458ae838f6866dc6a8fe9377e1a152,
  0x323117e9c7236cba65c339711c1414fed0aaad26b0cbdf19d666ac08110a460,
  0x15ee19dcd9c64aecc855a6645d7076c366bb12264c352da67eddc4635463ef8,
  0x2d3496f28f2f6954bf73ade176e5f7af69a464e7c1105d859cbd3719dfa3182,
  0x3499e0a724bcb863432037dbd01aa6dbc573bbed6813aa4d19b1a3de80190e8,
  0x2714a7da5a37ff8c01d4e3b3fb9652d533163a9386e1a187ec235975bc25190,
  0x26177cf825f94d9cc5af45977aba3ccec4fc1ec7f010a00fb0a565973d10ff,
  0x1732e891ea2cc822d59d21f6816e00f5570778f71e543e45d51b52203c6bee2,
  0x252780c27fd0471354d1e09262f5f3c0847b7fee56aad54b1d98a0cf692f3ba,
  0x58d12b738d616834f7858c3ffae8f7908903cdc1869fcf655cf4bfec539cc6,
  0x3005c18c49080d41b66c19da261c8ee4d666640ca45c8055ac121249df2070a,
  0x21fee4b2da4d3ae1dc5a7d7826b1991ee3c7a981b3e8b4f5745350c1b98f523,
  0x398ad40892311067d3a909e1e7b88aa3ded298c485f1c31f5e1044f56f9334e,
  0x34d3f64a3c4c9e90f24d70ad950ec577a0082501b2daca44bfa665f5d14412c,
  0x371121f17776116f0234295ddfbfd59ad40b6b651fc0fab1ee84287c06b52fd,
  0x54bba61db362185bf2591f71ed6ab0361a91f02454a5b2d53f902fc3808a7b,
  0x11de2a4d27d46235f11259488b69c0e1b3bdb45888ca31694daee48b2696b74,
  0xb40344f621874afaae6cf8d328e5d4f97a235014b06580d27d3ff42b119b4e,
  0x2f85ba91b131a68dd76f4facd48e92dcda344992a03c7cab0c637c13c20cdf9,
  0x32bcd83d078d419bc1c15195af47dfd7b52504d922b97157518e4a705cfc231,
  0x2f3583daf651a138399ef5dadc9a2df8638cc37df93668858a7b314fd541a5e,
  0x23bb8d407acf3748540cf3388c4203192a36d8fbd4255c80de0a33cff42dfb,
  0x1f54c746d0aa95646a402fe0ae45d33bfa577cea065a42f993b342a7b55ce29,
  0x378cd3076106b7f72953d50b7fbe40a0b3b26034ec1b1bd2097c922eed95c0d,
  0x2874b6e3897237eb0683749762c2f8be42aef28a5c07287a06a5e3bc85c8934,
  0x6c3eec60fc9c06f60f0dd48bc127c0eead47b59c1eba7c28b6f7818ea4993f,
  0x23be6c3dc1802728229877a5899aac6f02c98b2b1449e49e6446ab7c88db22b,
  0x1cb04aff57c0c4023c7c92498d29cdbc576d04845969963e987bfe03e7a54e7,
  0x28ffa58e4ad7cf2a167858b8ab4cc2269b3afa2f4ff39176ba14159d106f838,
  0x5392166c3ef6781507dd17c6ceb155175c7702feee8d87f1191d4ddc14aa4e,
  0x1e972f76478922290ea1524b4750930e0323ebdeef5a1f18ca7d876f2464384,
  0x1177db4ed464a8ac87ed4b9d834bba0a4a1cb38765179d42a756dc2a1225bea
]
def rawY : Array Nat := #[
  0x270d10afb4,
  0xeb2be26a9b,
  0xc3bed4a81c,
  0x52ad8b1cef,
  0xf346bfb6ac,
  0x88b56b44ab,
  0x92204e1aef,
  0x62084a1864,
  0x39f7af072f,
  0xb3eeeace75,
  0x83f3df8ec1,
  0xa9dc3d5287,
  0x857a743259,
  0xab06fe64a2,
  0x7b718d77dc,
  0xb8b4a98ef5,
  0xab328e3c03,
  0x1d1816f6da,
  0xad0235c0d1,
  0x2e2cd47002,
  0x3937bd8bc3,
  0x296489d403,
  0x2c35b94f2b,
  0x18fc82a4de,
  0x3231772eff,
  0x82a060f417,
  0xf97cb269d0,
  0xe99d5eaaf3,
  0xd4d28f600f,
  0x48ad010fba,
  0xba838a5d40,
  0x678781b94,
  0x31889d171c,
  0xe639b91f70,
  0xb533bab2ba,
  0xd1e7232197,
  0x1587cb9556,
  0x2066c6db7d,
  0x33678ad290,
  0xb4fdd552d2,
  0xb1e1f542e6,
  0x75efdeac07,
  0x6f69296a6e,
  0x6e6a4352a0,
  0x4f5df9aa2b,
  0x51c1aa07e3,
  0xd3ed921def,
  0xf7fc6dd2e5,
  0xcb21557539,
  0x36f6c2f9ef,
  0x1d8a7b3ba4,
  0xb8465e992b,
  0x89cf128b1a,
  0x887e455e31,
  0xf3a225a00,
  0xacebac9c84,
  0xa81fce23b1,
  0x9996c9ba56,
  0xcdd588d3d1,
  0x8a38ce427d,
  0x2069e5b094,
  0x99108d9777,
  0xdc3cc6f09a,
  0x5da7f9b1ef,
  0x683a3bd665,
  0x130a5585b8,
  0xe9d9812eee,
  0xef76cf8ca9,
  0x6c1722e335,
  0x1ab10afada,
  0x70ebc96f27
]
def rawRecvX : Array Nat := #[
  0x16768c74e45249e814da03f13b4acaf10622782929f200195ccd9e807022cd4,
  0x3a1f4a6acf24a183054c9d47a563ced8397d6348f6105ede49515e12519d3cf,
  0x51f8c6649ec15db5aa1d3c9a209dace5c0dfc098b2f2994cb84bc354b85ad8,
  0x3ca2e6375cc31e0afb21745dd3ea7d4777e73761ca8d3b837d5b97be839a8d2,
  0x2a12518419e0ab00d6173c9d3e753950245bd7f6bbc498c1550da9563dc8aab,
  0x125b46f1bb94941a91cd42425259c6d70bdcb502e0a175ae379a0625bd4376d,
  0x319398960ea34d42bbec020ef989ebf78b5bc62a568067b43c6e5d7cf7c6863,
  0x7434dcf9edda90224ef0711ead73bc9611e6e374dcc851baaa60cdb4c8b507,
  0x12361540bc65c9b1b9f64daf86f0a247f1ac84c6381e650c11daab9748508a7,
  0x1de091fcf9d814b213e8ec86a52c1fba8a86a2f1e72b8e5af25b74bf0056f6d,
  0x22591c35c00d5731c098e8ebb5a6d5c38bb0f9a4971312fdbbb37ee0829640f,
  0x152e910731df46d36f14b1213e20d9fb0636e3dc354cd1dd5436c7f3099af6,
  0x3d6327c3c39dde5ef708719fa53df7446311e4c08f78c84141e6ec12f8dcf57,
  0x2cee737f1a201f648748c3e83240433b7616a4a3975c8b29b943459bcc4ec87,
  0x27bbae28eaedb3741cbb14aac05ac5f139e944a3bdb11efafb1891b423c1f60,
  0xb8b0a69c40b480b526d98a933ba4aa4e0fa43cff94d89ab8176c7d43fc5e6b,
  0xc3c99b17ef381376252a15cdf895f3950e856c33bdf7d255844da611ef57de,
  0x2442d6123fab21ed63592a4b423a31edf0ad274c0957096e605623d905c0143,
  0x6f10524e19e1915e02017015300d0dff811b5317d5c0e1973ca8b56c3f9e5d,
  0xb0aa0f7b1335265361eb82b153b45cb77a0909a8f7d2ae96dd5ee0f84a0203
]
def rawRecvY : Array Nat := #[
  0x3ea,
  0x12f,
  0x68,
  0x399,
  0x292,
  0x55,
  0x332,
  0x28c,
  0x72,
  0x103,
  0x276,
  0x38a,
  0x286,
  0x193,
  0x10e,
  0x13a,
  0xe2,
  0x322,
  0x261,
  0xd3
]
def rawJ : Array Nat := #[
  0x5e05c33cb0a57694ad069a34d48db1e96309e6f69d93d49426d1db5c4e3551e98910eac326e4c7c1f125a5a862983ccf73e1b25e26cbafe8b575d02c1034b996b881bab0d0832ac,
  0x100200319061ef88ac445c1edb4b53511ee6a699055b7c9c4174470281dfca6151bf17f735d0a5bc4ec75df6873a31ef5aaac8630a3e37f556f85f799ac92dc9e86dcd7a11bb6a1a42,
  0x4000035378e114bf6bfb51331890d4bcf77f6d7e92120be846aee6cb57e4f549c6cdf754eb69095ad8dad6e102f7f3deda879fcd5b734cc1b755032869bbcdb695a1d4b4421ff7bf33c7,
  0x100000003d0c41af30d44e41950b86e802ff6e0fd9459d21372c9b55b4ef9bea28a92e11752fcecaa23500ade11559363e8410701ba20136456afa885642029bc7a79b12aa93fae66e5971d,
  0x400000000025b736c578b3fa6e9823d26b6b29daad19cb5ab674e39020bf82dc0448e25b14a3360ec20574601bb75c4a0de755237b41a489ead57ad0a4a3e36a9249cdf8d277e72dd1052b956,
  0x100000000000035c49954e11fd12e7ca93d166189966a247e50a7c2bd917270083e2dc6f106565e1b5a0bec8aee23927d772242934c8390f9a9fe96d55ea23b83a33926a94d22a75d9f3a1569caa,
  0x400000000000000161ce62c11e49e93697682bc721c7ad1b974ef6e7d6e5acf395d9c66bfd06ecfbddd4bca5414e822c2aa92d50be198910a3de5c93598a0df36f14faecdb63fc6921c042f8950ac9,
  0x1000000000000000000f4e911563f23bae40234861af30eb20eea5211cca1418a091af735fd4b46dd9233a64a22c49109f10e2f738a345ba3048b88030ba38457a6454f5312ff2d7564ff3aaef312c35c,
  0x400000000000000000000872c100f34376f883218e81df6834ecc8da3aed45a04dc10886496ef1512d2d875b8aecfe7abe218b661ea40e29ec806a7a806ef958befa32a523dde2070e466764dad1e04cb63,
  0x100000000000000000000003052b98dc9d59fa1c1d72c03c2a8a09f1638d187e4750546883399878df6d80a45226b434d39165b8faa4e77cd905dec931c3483fc5db0c35cb1b8efa34ebb6a289408d609af866,
  0x40000000000000000000000003e994cf55d1c33164e2ad0881262032d1bf2b5b586e6d2136a6e3999d097815f0c79581649c77262f7a79f6bdccbdd72fa676625ec1b32c3c3783acfb2dd9926cde288fc576cbe8,
  0x1000000000000000000000000000305d2ad24e0857e84da6640bd8c787fcdc6d33da178a937849dde132b7f9208a838f928611ecad2ad41698f8b3a3567ed709e4a7335d6677c9dbb848b6482956c47ec38a7675779,
  0x40000000000000000000000000000015517558ec1e4d32586a29409322cdc7f1ed0e06a4c63c17250b2d4dda25503a58afc295e2cecba832582e30a332ee67692abde32f02656ec4e416cd149166c197cb881e4876d57,
  0x10000000000000000000000000000000011d466b2e20a2cf48816f4335984440a4998f43de470ec8915cafb919cd813c6e9a88830af2ef207ef0f96f5db60166e1ff274df75e217ead42b31b5dbb1a3e359df1ed6bf24a7f
]
def rawF : Array Nat := #[
  0x1b3c553072dd15daa9eb08a9a87b237cc8aec704f3900e41154,
  0x4007af0c3c38bf4f9051a3a0006093f69a90759dde48916cf92bd,
  0x10000019075542d22b7e73731c0fcb71be2687efccba42ad70f25b44,
  0x40000000e77bcdabc6bae2f55142c129f5ecdedbb8e5ea4ae8d12c05e1,
  0x1000000000025955c646ec3695eb504b44b8caddf050b14ba5ff54d31ae1c
]
def rawFP : Array Nat := #[
  0x2c7b8cb9e8514,
  0xf989a08094d3,
  0x10940940c59a1,
  0x3ecb88236dc79,
  0x38e8351c1dd2c,
  0x35896a7cc7f73,
  0x14f94316c2798,
  0x3a6f258f6656f,
  0x3014569b6f092,
  0x3659edf717d75,
  0x2fcd428294499,
  0x165ece503a3cb,
  0x3072cdacd6c04,
  0x24a276eaaee0b,
  0x125c8963b5f63,
  0x39f2de1ee2094,
  0x2985758895f9f,
  0x1755d2bca06a3,
  0x6e9797ec7fd9,
  0x217b980163f8f,
  0x21d066edec4c9,
  0x85c038ef0a69,
  0x1b6d86e60847f,
  0x296ec995787a1,
  0x348b0287c86f6,
  0x333e77bb16f94,
  0x2a1a366795ad6,
  0x2a7d2e75ce202,
  0x9b1d4080131b,
  0x1ec13a15afde9,
  0x5a631992279d,
  0x296733e6e017d,
  0x28c801a23c4db,
  0x2b2d9ddae07d,
  0x3900a94a934a3,
  0x1976fc0805d2d,
  0x3c1b37370beb3,
  0x3dae8f468f1a,
  0x379cb1a78114d,
  0x346ade734de65,
  0x3d0c37c981167,
  0x32a2fb8fb1392,
  0x2f1afe046dd09,
  0x790abc4f1059,
  0x3f5d418c5189,
  0x211a35afd919a,
  0x2575ff2b100bb,
  0x2c0b4763f536,
  0x3c2963d6ada87,
  0x17e476a869f73,
  0x18195391529f1,
  0x18c18666f8b5e,
  0x260bcdc9ba88d,
  0x1edb3febaed0e,
  0x3c02ee32533e,
  0x25a6a8adb46d,
  0x225590bbafbc7,
  0x18bd5e8c54dc9,
  0xd5cac5199fcf,
  0x2179cb9ddc30b,
  0xab89a2274c9b,
  0xa973afc84c19,
  0x1c0a7bd27dede,
  0x3e44d76780657,
  0x53347dbcf038,
  0x2f27d78867ca,
  0x188e396304f28,
  0x39ee07ecb9723,
  0x1bf92b1940339,
  0x3b3da93147870,
  0xec5e2da96b80
]
def rawJAe : Array Nat := #[
  0xd9aa560e212512665f403483b983c7dfe0b404a7e384cbeaae1e2fdca1c4800a419b8399569e55cd6124330e770a,
  0x36b09b58dceac9d75870354e7ac72d58c4aa7ce498753d02925d822b7b4e69f59a6986c9a2cc659ccc7d82ef65148,
  0x20404add26636c0f3294426e831b80701b2a6292a56295e2d9dbbc8a07a67b0493b6900cad413a3578b99fe5cb3b0,
  0x1fd8bcb8b14811e71092e046e3721e2a88aacc875a56ea6a47f123a4fe5777f884fb9056052039f21576f1abbc0bb,
  0x857b3a326157516f052e4e6c8bde55f3ea1b93204561851d00a6dfc02a46979836a870dcc39b5d1cb55959f202a9,
  0x2511883be9046f33ef382933eb0b77e298dfcfe2d4906cf6769e79a952fb6b25c224991200807e6242ae883bb5e95,
  0x1d0cdb130a3e7874ac72d111871debe457c6c087ce29d8dc31fc241f8a7c81093fc426d410dc27efd480a0d5f826c,
  0x1a39fc1a4fedb2408fa1c99121e7c3ddbdad0f4ed5e1b4463524e0b57cda5918638286f9416e947b23bb6cdc4b27b,
  0x3a7dca082c632a59025eec6348aeb4f37fa3a8d29b72b9a0d113acf3c19b668e0fc0a2378873a05f76c02cb988a30,
  0x1c000930e6daea8491219a831899ae38e9840732ca37f0f3c893058b80be5296a515a77c895ca037fd275f87e7cc5,
  0xa790dea4df22b66010e4088b850a95f7f704ca811fc1c8793dbc4d89fcfb6d4dfbe78534761d213e3acbd53b3a11,
  0x2ac14de3ea7b56477c76a3a6d9c9c5f35a69e2a4b68f64206617e8be76ba5708f4a357a206606f036ed6651d981ef,
  0x3d66b3b7f05b1e124fda6617b0212bb7899aa3640b848c79dbec4adce1d9d2ae9e8580dface7ac55dcc4a5dc9e205,
  0x1189e1e2af229a0a205b03d7610865551e148c57b9e5044f7a272924b9f1702b841023755f397eaa7052cebb32e7b
]
def rows : Array Nat := #[
  0,
  1,
  2,
  3,
  4,
  5,
  6,
  7,
  8,
  9,
  10,
  11,
  12,
  13,
  14,
  15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23,
  24,
  25,
  26,
  27,
  28,
  29,
  30,
  31,
  32,
  33,
  34,
  35,
  36,
  37,
  38,
  39,
  40,
  41,
  42,
  43,
  44,
  45,
  46,
  47,
  48,
  49,
  50,
  51,
  52,
  53,
  54,
  55,
  56,
  57,
  58,
  59,
  60,
  61,
  62,
  63,
  64,
  65,
  66,
  67,
  68,
  69
]

def X (l : Fin 71) (i : Fin 25) : Nat := radixDigit 1024 (rawX[l.val]!) i
def Y (l : Fin 71) (j : Fin 4) : Nat := radixDigit 1024 (rawY[l.val]!) j
def RX (l : Fin 20) (i : Fin 25) : Nat := radixDigit 1024 (rawRecvX[l.val]!) i
def RY (l : Fin 20) (j : Fin 1) : Nat := radixDigit 1024 (rawRecvY[l.val]!) j
def J (d : Fin 14) (l : Fin 71) : Nat := radixDigit 1024 (rawJ[d.val]!) l
def F (g : Fin 5) (i : Fin 25) : Nat := radixDigit 1024 (rawF[g.val]!) i
def FP (l : Fin 71) (g : Fin 5) : Nat := radixDigit 1024 (rawFP[l.val]!) g
def JA (d : Fin 14) (t : Fin 37) : Nat := radixDigit 1024 (rawJAe[d.val]!) t
def rowIndex (i : Fin 70) : Nat := rows[i.val]!
theorem rowBound : ∀ i : Fin 70, rowIndex i < 108 := by decide +kernel

-- Actual exclusive-cell coordinate enumeration. All source record cells
-- are literal: i<6 & j>=1 (owner i), or i>=6 & j=0 (owner 0).
def cellI (t : Fin 37) : Fin 25 :=
  ⟨if t.val < 18 then t.val/3 else t.val-18+6, by split <;> omega⟩
def cellJ (t : Fin 37) : Fin 4 :=
  ⟨if t.val < 18 then t.val%3+1 else 0, by split <;> omega⟩
def owner (t : Fin 37) : Fin 25 :=
  ⟨if t.val < 18 then t.val/3 else 0, by split <;> omega⟩
theorem exclusive_actual (t : Fin 37) :
    ((cellI t).val < 6 ∧ 1 ≤ (cellJ t).val ∧ owner t = cellI t) ∨
      (6 ≤ (cellI t).val ∧ (cellJ t).val = 0 ∧ (owner t).val = 0) := by
  by_cases h : t.val < 18
  · left
    refine ⟨?_, ?_, ?_⟩
    · simp only [cellI, if_pos h]
      omega
    · simp only [cellJ, if_pos h]
      omega
    · apply Fin.ext
      simp only [owner, cellI, if_pos h]
  · right
    refine ⟨?_, ?_, ?_⟩
    · simp only [cellI, if_neg h]
      omega
    · simp only [cellJ, if_neg h]
    · simp only [owner, if_neg h]

-- Ordinary B velocity projected by F; width-one receiver u=0.
theorem FP_actual : ∀ (l : Fin 71) (g : Fin 5),
    FP l g = (∑ i : Fin 25, F g i * X l i) % 1009 := by decide +kernel
-- J times the literal product column at an exclusive cell.
theorem JA_actual : ∀ (d : Fin 14) (t : Fin 37),
    JA d t = (∑ l : Fin 71, J d l * X l (cellI t) * Y l (cellJ t)) % 1009 := by decide +kernel

def deltaIndex (j : Fin 70) : Fin 14 := ⟨j.val / 5, by omega⟩
def normalIndex (j : Fin 70) : Fin 5 := ⟨j.val % 5, by omega⟩
def extraIndex (i : Fin 70) : Fin 37 := ⟨rowIndex i-71, by have := rowBound i; omega⟩
def fastEntry (i j : Fin 70) : Nat :=
    if h : rowIndex i < 71 then
      (J (deltaIndex j) ⟨rowIndex i,h⟩ * FP ⟨rowIndex i,h⟩ (normalIndex j)) % 1009
    else
      (JA (deltaIndex j) (extraIndex i) * F (normalIndex j) (owner (extraIndex i))) % 1009
def actualEntry (i j : Fin 70) : Nat :=
    if h : rowIndex i < 71 then
      (J (deltaIndex j) ⟨rowIndex i,h⟩ *
        ((∑ u : Fin 25, F (normalIndex j) u * X ⟨rowIndex i,h⟩ u)%1009)) % 1009
    else
      (((∑ l : Fin 71, J (deltaIndex j) l * X l (cellI (extraIndex i)) *
          Y l (cellJ (extraIndex i)))%1009) * F (normalIndex j) (owner (extraIndex i))) % 1009

theorem fast_equals_actual : ∀ i j : Fin 70, fastEntry i j = actualEntry i j := by
  intro i j
  by_cases h : rowIndex i < 71
  · simp only [fastEntry, actualEntry, dif_pos h, FP_actual]
  · simp only [fastEntry, actualEntry, dif_neg h, JA_actual]

theorem inverse_entries : ∀ i j : Fin 70, FBRadixWitness02.A i j = fastEntry i j := by decide +kernel

theorem actual_entries (i j : Fin 70) : FBRadixWitness02.A i j = actualEntry i j :=
  (inverse_entries i j).trans (fast_equals_actual i j)

theorem actual_selected_inverse : natZMatrix 1009 actualEntry *
    natZMatrix 1009 (fun i j : Fin 70 => radixDigit 1073741824 (FBRadixWitness02.PC i) j) = 1 := by
  have eq : natZMatrix 1009 actualEntry = natZMatrix 1009 FBRadixWitness02.A := by
    ext i j
    change (actualEntry i j : ZMod 1009) = (FBRadixWitness02.A i j : ZMod 1009)
    rw [actual_entries]
  rw [eq]
  exact FBRadixWitness02.inverse

#print axioms exclusive_actual
#print axioms FP_actual
#print axioms JA_actual
#print axioms actual_entries
#print axioms actual_selected_inverse

end RectangularH3.FBOriginalV24.FBPhysicalPair02
