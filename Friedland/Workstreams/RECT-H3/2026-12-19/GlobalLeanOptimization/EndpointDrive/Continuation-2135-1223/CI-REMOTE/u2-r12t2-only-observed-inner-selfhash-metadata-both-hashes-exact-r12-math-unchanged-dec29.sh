#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
TR=$(mktemp -d "$RUNNER_TEMP/h3-r12-raw-transport.XXXXXXXX")
mkdir -p "$TR/bin" "$TR/permits"
export H3_RAW_TRANSPORT_DIR="$TR/permits"
export H3_RAW_REAL_CURL="$(command -v curl)"
test -x "$H3_RAW_REAL_CURL"
cat > "$TR/h3_raw_transport.py" <<'H3_RAW_H3_RAW_TRANSPORT_PY'
"""Read-only raw.githubusercontent.com transport only; unchanged signed inputs."""
import contextlib
import datetime
import email.utils
import fcntl
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

MAX_ATTEMPTS = 3
MAX_RETRY_AFTER = 12.0
MAX_RETRY_WINDOW = 35.0
MAX_SLOT_WAIT = 35.0

def is_raw(url):
    if not isinstance(url, str):
        url = getattr(url, "full_url", "")
    parts = urllib.parse.urlsplit(url)
    return parts.scheme == "https" and parts.hostname == "raw.githubusercontent.com"

def wait_seconds(value, attempt):
    fallback = min(MAX_RETRY_AFTER, 2.0 ** attempt)
    if value is None:
        return fallback
    try:
        seconds = float(value.strip())
    except (ValueError, AttributeError):
        try:
            instant = email.utils.parsedate_to_datetime(value)
            if instant.tzinfo is None:
                instant = instant.replace(tzinfo=datetime.timezone.utc)
            seconds = (instant-datetime.datetime.now(datetime.timezone.utc)).total_seconds()
        except (ValueError, TypeError, OverflowError):
            return fallback
    if not 0 <= seconds < float("inf"):
        return fallback
    return min(MAX_RETRY_AFTER, max(fallback, seconds))

class Permit:
    def __init__(self):
        self.file = None

    def __enter__(self):
        root = Path(os.environ["H3_RAW_TRANSPORT_DIR"])
        end = time.monotonic() + MAX_SLOT_WAIT
        while time.monotonic() < end:
            for index in range(2):
                f = (root / ("slot-%d.lock" % index)).open("a+b")
                try:
                    fcntl.flock(f.fileno(),fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    f.close()
                    continue
                self.file = f
                return self
            time.sleep(0.15)
        raise TimeoutError("two-slot raw transport permit wait exhausted")

    def __exit__(self,*_):
        if self.file is not None:
            fcntl.flock(self.file.fileno(),fcntl.LOCK_UN)
            self.file.close()
            self.file = None

def can_retry(start,attempt,delay):
    return attempt < MAX_ATTEMPTS and time.monotonic()-start+delay <= MAX_RETRY_WINDOW

class RawResponse:
    def __init__(self,r,permit):
        self._r=r
        self._permit=permit
    def __getattr__(self,k):
        return getattr(self._r,k)
    def __enter__(self):
        return self
    def read(self,*args,**kwargs):
        try:
            x=self._r.read(*args,**kwargs)
        except BaseException:
            self.close()
            raise
        amt=args[0]if args else kwargs.get("amt")
        if amt is None or amt < 0 or not x or len(x)<amt or getattr(self._r,"closed",False):
            self.close()
        return x
    def close(self):
        if self._permit is not None:
            try:
                self._r.close()
            finally:
                self._permit.__exit__(None,None,None)
                self._permit=None
    def __exit__(self,*_):
        self.close()
    def __del__(self):
        try:self.close()
        except Exception:pass

def install():
    original=urllib.request.urlopen
    if getattr(original,"_h3_raw_transport",False):
        return
    def bounded_urlopen(url,*args,**kwargs):
        if not is_raw(url):
            return original(url,*args,**kwargs)
        started=time.monotonic()
        for attempt in range(1,MAX_ATTEMPTS+1):
            permit=Permit()
            permit.__enter__()
            try:
                response=original(url,*args,**kwargs)
                return RawResponse(response,permit)
            except urllib.error.HTTPError as err:
                permit.__exit__(None,None,None)
                delay=wait_seconds(err.headers.get("Retry-After")if err.headers else None,attempt)
                if err.code!=503 or not can_retry(started,attempt,delay):
                    raise
                err.close()
                print("H3_RAW_TRANSPORT urllib HTTP503 retry=%d wait=%.1fs"%(attempt,delay),flush=True)
                time.sleep(delay)
            except BaseException:
                permit.__exit__(None,None,None)
                raise
        raise RuntimeError("bounded raw transport exhausted")
    bounded_urlopen._h3_raw_transport=True
    urllib.request.urlopen=bounded_urlopen
H3_RAW_H3_RAW_TRANSPORT_PY
cat > "$TR/sitecustomize.py" <<'H3_RAW_SITECUSTOMIZE_PY'
from h3_raw_transport import install
install()
H3_RAW_SITECUSTOMIZE_PY
cat > "$TR/bin/curl" <<'H3_RAW_RAW_ONLY_CURL_PY'
#!/usr/bin/env python3
"""Invoke unchanged real curl for non-raw; only raw retry/scheduling differs."""
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from h3_raw_transport import is_raw,Permit,wait_seconds,can_retry,MAX_ATTEMPTS

args=sys.argv[1:]
urls=[a for a in args if a.startswith(("https://","http://"))]
real=os.environ["H3_RAW_REAL_CURL"]
if len(urls)!=1 or not is_raw(urls[0]):
    os.execv(real,[real,*args])

# Replace only curl's own retry policy for this raw read. The wrapper
# handles observed 503 with bounded Retry-After, keeping all file caps,
# timeouts, TLS flags, URLs and the caller's exact SHA checks unchanged.
out=[]
skip=False
for a in args:
    if skip:
        skip=False
        continue
    if a in ("--retry","--retry-delay","--retry-max-time"):
        skip=True
        continue
    if a.startswith(("--retry=","--retry-delay=","--retry-max-time=")):
        continue
    if a in ("--retry-all-errors","--retry-connrefused"):
        continue
    if a in ("-D","--dump-header") or a.startswith("--dump-header="):
        raise SystemExit("raw transport refuses conflicting dump-header flag")
    out.append(a)
if skip:raise SystemExit("raw curl malformed retry flag")
start=time.monotonic()
for attempt in range(1,MAX_ATTEMPTS+1):
    fd,header=tempfile.mkstemp(prefix="h3-raw-headers.",dir=os.environ["H3_RAW_TRANSPORT_DIR"]);os.close(fd)
    try:
        with Permit():
            result=subprocess.run([real,*out,"--retry","0","--dump-header",header],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        rows=Path(header).read_bytes().decode("latin1").splitlines()
        status=None
        retry_after=None
        for l in rows:
            if l.startswith("HTTP/"):
                parts=l.split()
                if len(parts)>1 and parts[1].isdigit():
                    status=int(parts[1]);retry_after=None
            elif l.lower().startswith("retry-after:"):
                retry_after=l.split(":",1)[1].strip()
        failed503=(status==503 or bool(re.search(rb"returned error:\s*503\b",result.stderr)))
        if not failed503:
            sys.stdout.buffer.write(result.stdout)
            sys.stderr.buffer.write(result.stderr)
            raise SystemExit(result.returncode)
        delay=wait_seconds(retry_after,attempt)
        if not can_retry(start,attempt,delay):
            sys.stderr.buffer.write(result.stderr)
            raise SystemExit(result.returncode or 22)
        print("H3_RAW_TRANSPORT curl HTTP503 retry=%d wait=%.1fs"%(attempt,delay),file=sys.stderr,flush=True)
        time.sleep(delay)
    finally:
        Path(header).unlink(missing_ok=True)
raise SystemExit(22)
H3_RAW_RAW_ONLY_CURL_PY
chmod 700 "$TR/bin/curl"
export PATH="$TR/bin:$PATH"
export PYTHONPATH="$TR${PYTHONPATH:+:$PYTHONPATH}"
test "$(command -v curl)" = "$TR/bin/curl"
python3 -c 'import urllib.request; assert getattr(urllib.request.urlopen, "_h3_raw_transport", False)'
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/5090c8bbbd562655f8de05e7b888d4df9a5b81d5/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-r12-only-actual-final-allocation-prop-let-lint-and-two-unstarted-original-small-endpoints-dec29.sh' -o "$TR/inner.sh"
test "$(wc -c < "$TR/inner.sh")" -eq 37845
printf '%s  %s\n' '79f2384e695c34c02a74be047fa44a51c9838923205790ca77c95d417be8e5eb' "$TR/inner.sh" | sha256sum -c -
printf 'H3_RAW_TRANSPORT_OUTER_CAPSULE_SHA=%s VERIFIED_INNER_CAPSULE_SHA=%s\n' "$CAPSULE_SHA" '79f2384e695c34c02a74be047fa44a51c9838923205790ca77c95d417be8e5eb'
exec env H3_OUTER_TRANSPORT_CAPSULE_SHA="$CAPSULE_SHA" CAPSULE_SHA='79f2384e695c34c02a74be047fa44a51c9838923205790ca77c95d417be8e5eb' bash "$TR/inner.sh"
