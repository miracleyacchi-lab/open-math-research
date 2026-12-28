#!/usr/bin/env bash
# Raw declaration metadata only from exact original nested Git providers.
# No research environment import, theorem checking, or official cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-native-core-definition-locator-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-meta.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=OriginalNativeFBCoreExactMetadataLocatorDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=false lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
cat > "$M.lean" <<'META_EOF'
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

/- Metadata only. This program never imports a research module, never adds
   any declaration, and never calls kernel proof verification. -/
unsafe def main (args:List String):IO Unit := do
  let mut donor:Std.HashMap Name (String×ConstantInfo):={}
  let mut keep:Array CompactedRegion:=#[]
  let mut duplicates:Nat:=0
  for f in args do
    let (md,reg)←readModuleData ⟨f⟩
    keep:=keep.push reg
    IO.println s!"RAW_PROVIDER\t{f}\t{md.constants.size}"
    for ci in md.constants do
      if let some (_,old):=donor[ci.name]? then
        if old.type != ci.type || old.levelParams != ci.levelParams then
          IO.println s!"DUPLICATE_DIFFERENT_TYPE\t{ci.name}\t{f}"
        duplicates:=duplicates+1
      else
        donor:=donor.insert ci.name (f,ci)
  let needles:List String:=["U5PositiveLowPhysicalCoreDec26","u5OriginalRealTwoPacketSeatsDec26"]
  let mut roots:List Name:=[]
  for needle in needles do
    let found:=donor.toList.filter fun (n,_)=>n.toString.endsWith ("."++needle)
    if found.length != 1 then
      throw <| IO.userError s!"ROOT_COUNT_NOT_EXACT {needle} {found.length}"
    for (n,(provider,ci)) in found do
      IO.println s!"ROOT\t{n}\t{provider}\t{ci.getUsedConstantsAsSet.toList.length}"
      roots:=n::roots
  let mut todo:=roots
  let mut seen:NameSet:={}
  let mut misses:Nat:=0
  let mut found:Nat:=0
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if let some (provider,ci):=donor[n]? then
      found:=found+1
      let deps:=ci.getUsedConstantsAsSet.toList
      IO.println s!"FOUND\t{n}\t{provider}\t{String.intercalate "," (deps.map (·.toString))}"
      if ci.isUnsafe || ci.isPartial then IO.println s!"UNSAFE_OR_PARTIAL_METADATA\t{n}"
      match ci with
      | .inductInfo i => todo:=i.all++i.ctors++deps++todo
      | .ctorInfo c => todo:=c.induct::deps++todo
      | .recInfo r => todo:=r.all++deps++todo
      | _ => todo:=deps++todo
    else
      misses:=misses+1
      IO.println s!"MISSING\t{n}"
  IO.println s!"METADATA_DONE\tfound={found}\tmissing={misses}\tregions={keep.size}\tduplicates={duplicates}\troot_count={roots.length}"
META_EOF
cat > v395-544-exact-git-nested-provider-metadata.json <<'LOCATOR_EOF'
{
  "repo": "miracleyacchi-lab/open-math-research",
  "commit": "a38138f31a2ed39821d378e8a4f8690391c6044b",
  "dir": "friedland/h3/recovery-20261228",
  "archive_pins": {
    "H3-Mid-0.zip": {
      "total_bytes": 361521382,
      "partsize": 8000000,
      "part_count": 46,
      "wrapper_sha256": "ae59792cacc78c55829bbbed8b9d31fe64fafe3d9ef32dc29b64fac577363a3c",
      "central_metadata_confirmed": true,
      "actual_whole_wrapper_readback": false
    },
    "H3-Mid-1.zip": {
      "total_bytes": 372836760,
      "partsize": 8000000,
      "part_count": 47,
      "wrapper_sha256": "56b31f8eb61e1efb772cd96e2679751ce856377880ef6bd8a144d8799e407cd6",
      "central_metadata_confirmed": true,
      "actual_whole_wrapper_readback": false
    }
  },
  "members": [
    {
      "archive": "H3-Mid-1.zip",
      "member": "0e7eead51dfc/H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part05of07.tar.zst",
      "uncompressed_bytes": 24040208,
      "compressed_bytes": 23973485,
      "expected_sha256": "0e7eead51dfcdfa819e9ad24f1c38426be0d8c068e824d5aa6c266d1fef9928f",
      "physical_raw_count": 130,
      "actual_remote_member_readback": false,
      "source_existing_receipt": "restored-h3-1227/meta-verified/remote-separated-2221-physical-results.json",
      "metadata_only": "HTTP206 raw Git central directory, exact member names+sizes, prefix equals full prior exact SHA first12"
    },
    {
      "archive": "H3-Mid-1.zip",
      "member": "3147b7c16818/H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part06of07.tar.zst",
      "uncompressed_bytes": 23955157,
      "compressed_bytes": 23889086,
      "expected_sha256": "3147b7c16818c2c20d9fc8f0c5a55cb98bf00d4dfe3144899adca17c71ec00a7",
      "physical_raw_count": 207,
      "actual_remote_member_readback": false,
      "source_existing_receipt": "restored-h3-1227/meta-verified/remote-separated-2221-physical-results.json",
      "metadata_only": "HTTP206 raw Git central directory, exact member names+sizes, prefix equals full prior exact SHA first12"
    },
    {
      "archive": "H3-Mid-0.zip",
      "member": "ecdf91517cfb/H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part07of07.tar.zst",
      "uncompressed_bytes": 7599332,
      "compressed_bytes": 7572393,
      "expected_sha256": "ecdf91517cfba70891d4610ac8f22567cea0f5fdd6048fdc7e59c496a771a78c",
      "physical_raw_count": 10,
      "actual_remote_member_readback": false,
      "source_existing_receipt": "restored-h3-1227/meta-verified/remote-separated-2221-physical-results.json",
      "metadata_only": "HTTP206 raw Git central directory, exact member names+sizes, prefix equals full prior exact SHA first12"
    }
  ],
  "physical_raw_count": 347,
  "status": "Actual raw definition carrier recovery from three previously located immutable Git nested chunks. No whole wrapper SHA claim, all 3 inner archive expected SHA mandatory."
}
LOCATOR_EOF
cat > restore-selected.py <<'RESTORE_EOF'
#!/usr/bin/env python3
"""Recover only exact named v395 nested members from fixed Git ZIP wrappers.
No local implicit large fetch: run explicitly in a suitably sized new remote staging dir.
Outer central metadata alone is not verification; full INNER expected SHA is mandatory.
The outer wrapper's historically fixed SHA is recorded but not claimed reverified."""
import sys,pathlib,urllib.request,zipfile,hashlib,struct,io,json,zlib,os
p=pathlib.Path
if sys.argv[1:] not in [ ['--actual-remote-recover'], [] ]:raise SystemExit('pass --actual-remote-recover')
if not sys.argv[1:]:raise SystemExit('metadata only unless explicitly invoked on adequate remote environment')
info=json.load((p(__file__).resolve().parent/'v395-544-exact-git-nested-provider-metadata.json').open())
dst=p.cwd()/'nested-v395-544-recovered'
dst.mkdir(exist_ok=False)
base='https://raw.githubusercontent.com/'+info['repo']+'/'+info['commit']+'/'+info['dir']+'/'
def get(arch,part,start,length,actualpartsize):
 name=arch+'.part%03d'%part
 req=urllib.request.Request(base+name+'?range='+str(start)+'-'+str(length),headers={'Range':f'bytes={start}-{start+length-1}'})
 with urllib.request.urlopen(req,timeout=50) as r:
  assert r.status==206,(name,r.status)
  cr=r.headers['Content-Range']
  assert cr==f'bytes {start}-{start+length-1}/{actualpartsize}',(name,cr)
  b=r.read(length+1)
  assert len(b)==length,(name,len(b),length)
  return b
def stream(arch,start,length):
 w=info['archive_pins'][arch];q=w['partsize'];total=w['total_bytes'];assert 0<=start and start+length<=total
 while length:
  part,off=divmod(start,q);size=min(q,total-part*q);k=min(length,size-off,8*1024*1024)
  yield get(arch,part,off,k,size)
  start+=k;length-=k
def read(arch,start,n):return b''.join(stream(arch,start,n))
def metadata(arch):
 w=info['archive_pins'][arch];n=w['total_bytes'];tail=read(arch,n-min(65558,n),min(65558,n))
 e=tail.rfind(b'PK\x05\x06');assert e>=0
 x=struct.unpack_from('<4s4H2IH',tail,e);size,off=x[5:7];assert 0<size<4*1024*1024
 cen=read(arch,off,size);end=bytearray(tail[e:]);struct.pack_into('<L',end,16,0)
 return zipfile.ZipFile(io.BytesIO(cen+bytes(end)))
def materialize(item,zip0):
 arch=item['archive'];z=zip0.getinfo(item['member']);assert z.file_size==item['uncompressed_bytes'] and z.compress_size==item['compressed_bytes']
 assert z.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED);assert not (z.flag_bits&1)
 hdr=read(arch,z.header_offset,30);sig,*_=struct.unpack('<4s5H3I2H',hdr);assert sig==b'PK\x03\x04';nl,ex=struct.unpack_from('<2H',hdr,26)
 offset=z.header_offset+30+nl+ex
 nm=read(arch,z.header_offset+30,nl);assert nm.decode('utf-8' if z.flag_bits&2048 else 'cp437')==z.filename
 d=zlib.decompressobj(-15) if z.compress_type==zipfile.ZIP_DEFLATED else None
 sha=hashlib.sha256();crc=0;size=0
 target=dst/p(z.filename).name
 with target.open('xb')as f:
  for chunk in stream(arch,offset,z.compress_size):
   out=d.decompress(chunk) if d else chunk
   size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out)
  if d:
   out=d.flush();size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out);assert d.eof and not d.unused_data
 assert size==z.file_size and crc==z.CRC and sha.hexdigest()==item['expected_sha256'],(target,size,sha.hexdigest())
 print('ACTUAL_EXACT_INNER',target.name,size,sha.hexdigest(),flush=True)
for arch in info['archive_pins']:
 z=metadata(arch)
 for item in info['members']:
  if item['archive']==arch:materialize(item,z)
print('actual_selected_inner_archive_hashes=3/3; selected_raw_members_need_individual_expected_sha_check')
RESTORE_EOF
cat > selected-raw-pins.tsv <<'RAW_PINS_EOF'
dae501515cf1288e1f693edfc0b75946e12936725ea697c6e5f96b8091b04fb1	17786448	H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part05of07.tar.zst	Tiny193CanonicalStrongNativeGridSelectedFromCurrentRoot1225.olean
8b13f0643700029e1b2d8c2064fd5f58555a99dbcb02d38741bb18dfb602c1bd	7824624	H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part06of07.tar.zst	U5OnlyActualFiveThroughEightOriginalGridProofOnOfficialParentDec26.olean
bf2dfb7550ad0bec356fc4097e6b9e12e444ff55de17188d36ee5cca426d49e7	5735528	H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part06of07.tar.zst	U5CanonicalSelectedNaturalLowDegreesAndAllOwnerTinyGridDec26.olean
3011502ae9295cf879846f498eff1ef83723cc41b2466d484448040d708f370d	870552	H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part07of07.tar.zst	U5SharpLowOnlyActual118bSelectedOnOriginalTwinParentDec26.olean
RAW_PINS_EOF
printf '%s  %s\n' 8242f4c2214d5571d31f92a020ef6c52c93af5db5bfd2c90bccb116da9ad7868 "$M.lean" e7353a0940078ad1b5a623b633cadde838ea3489207408b4d16564d6a187802e v395-544-exact-git-nested-provider-metadata.json 1aec8fd7e41deb9e4987a32241eb92e694f9eaa4753b2160ceaa70f86743e734 restore-selected.py 41e703f55a74759075dfc56c422f9b97e07e81417d5e31d4496d04e99cc91fe6 selected-raw-pins.tsv | sha256sum -c - | tee input-check.log
timeout 260 python3 restore-selected.py --actual-remote-recover | tee exact-selected-inner-archives.log
mkdir selected-raw
while IFS=$'\t' read -r sha bytes arch name; do
  [[ "$name" =~ ^[A-Za-z0-9_.]+$ ]] && [[ "$arch" =~ ^[A-Za-z0-9_.-]+$ ]]
  timeout 80 tar --zstd -xOf "nested-v395-544-recovered/$arch" "$name" > "selected-raw/$name"
  test "$(stat -c %s "selected-raw/$name")" = "$bytes"
  printf '%s  selected-raw/%s\n' "$sha" "$name"
done < selected-raw-pins.tsv > actual-specified-raw.sha256
sha256sum -c actual-specified-raw.sha256 | tee selected-raw-check.log
# New metadata-only script under strict options; no theorem or research module import.
mapfile -t rawpaths < <(awk -F '\t' '{print "selected-raw/"$4}' selected-raw-pins.tsv)
/usr/bin/time -f 'metadata_elapsed_s=%e peak_rss_kib=%M exit=%x' -o metadata.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true --run "$M.lean" "${rawpaths[@]}" > metadata.tsv 2> metadata-stderr.log
grep -F 'METADATA_DONE' metadata.tsv
test "$(grep -c '^ROOT' metadata.tsv)" = "2"
test "$(grep -c '^RAW_PROVIDER' metadata.tsv)" = "4"
printf 'CI_FBFC_original_core_metadata=located; no_mathematical_proof_accepted; no_research_import; no_kernel_theorem_check; no_cut\n' | tee acceptance.log
files=("$M.lean" v395-544-exact-git-nested-provider-metadata.json restore-selected.py selected-raw-pins.tsv actual-specified-raw.sha256 selected-raw-check.log exact-selected-inner-archives.log metadata.tsv metadata-stderr.log metadata.metrics fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log)
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Original-Core-Exact-Raw-Definition-Location-Metadata-Only-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
B=$(stat -c %s "$A"); DIG=$(sha256sum "$A" | cut -d' ' -f1)
if (( B > 1048576 )); then printf 'H3_ARTIFACT_TOO_LARGE %s %s %s\n' "$A" "$B" "$DIG"; exit 6; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$A" "$B" "$DIG"
base64 -w3000 "$A" | sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$DIG"
