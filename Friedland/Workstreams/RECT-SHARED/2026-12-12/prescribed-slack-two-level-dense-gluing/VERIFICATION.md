# Executed validation
20000 arithmetic profiles a=3..52,S=0..19,20 allowed h per pair. 28 actual local full row ranks, 6 original global supported full row ranks: (3,15,24;r27), (3,14,22;r25), (3,13,20;r23) at 1009 and 1013. Cell tests capped at1200 rows; large a=5,6 profiles arithmetic only. Exact bounded binary64 integer accumulation under asserted 2^53 bound, then integer modulo, no numerical tolerance. High-owner arithmetic scan 71786 profiles, 71567 reduce conditionally to prior lemmas, 219 not reduced. Initial deficit-one extension failed budget assertion; corrected delta deficit. Preliminary common-row-supported (3,3,4) with 4 owners and one pure C-arm rank35/36 at both primes; support failure, not a generic rank obstruction. No Lean/kernel/official check. Full local source/log ZIP SHA256 302b0b3c27b17430079b71a816e4db6fb31079d80923e670ae660951307f157b.
Executed SHA256:
fast_rank.py 6d600c1262ced35cd7be45eb66787eada2f01c94eabdf0fe5b3a056ccf3640e5
verify_slack.py 09b16e426439cda461f621502a3af64b8f7d3d513cf87e5eae64840048cc0e8f
arith.log 0c8b57b051b525e2940f108180f7d0270fe61daed8cbd45899d907a8f6db6910
local.log af11bd384d3bc74d0a593ea9b14c64e8a6e4e099e850183bd4267602c0fa147c
global.log c4517a658031ccfc799a9ec5ba9ed10bfa9591f829940fec41e27f4ce2ec1fc4
high_owner_split.py 87675b07d86e1ec458548007a95bbe5aceb5e3f9d08c462a200600ed34aabf5a
high_owner_split.log ba0141a4aee467703b059be897e003d1c697fdc61d4ecc8c6f33ca291b36cb3b
Compact arithmetic.py is transcription of executed arithmetic checks, not independently rerun after packaging.
