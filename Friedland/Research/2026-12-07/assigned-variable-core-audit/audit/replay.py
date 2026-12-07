"""Re-execute the four supplied archives without changing their source files."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys, time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'audit' / 'replay'
OUT.mkdir(parents=True, exist_ok=True)
JOBS = [
    ('dynamic_quota', 'scan_new.py', ['40'], 'scan_replay.log'),
    ('dynamic_quota', 'family.py', [], 'family.log'),
    ('dynamic_quota', 'mixed.py', [], 'mixed.log'),
    ('dynamic_quota', 'near_cube.py', [], 'near_cube.log'),
    ('dynamic_quota', 'check.py', [], 'check.log'),
    ('dynamic_quota', 'near_small.py', [], 'near_small.log'),
    ('priority_lane', 'lanes.py', ['40'], 'lanes.log'),
    ('priority_lane', 'check_lane.py', [], 'check_lane.log'),
    ('priority_lane', 'family_arithmetic.py', [], 'family_arithmetic.log'),
    ('reduced_core', 'scan.py', ['80'], 'scan.log'),
    ('reduced_core', 'routing.py', ['60'], 'routing.log'),
    ('reduced_core', 'verify.py', [], 'verify.log'),
    ('reduced_core', 'verify_route.py', [], 'route_verify.log'),
    ('short_heads', 'complete_arithmetic.py', [], 'complete_arithmetic.log'),
    ('short_heads', 'overlap.py', [], 'overlap.log'),
    ('short_heads', 'verify.py', [], 'verify.log'),
]

def run(job):
    family, name, args, original = job
    target = OUT / (family + '_' + name[:-3])
    target.mkdir(exist_ok=True)
    source = ROOT / 'previous' / family
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    env['PYTHONPATH'] = os.pathsep.join([str(source), str(source / 'deps')])
    start = time.monotonic()
    log = target / 'stdout.log'
    with log.open('wb') as stream:
        try:
            result = subprocess.run([sys.executable, '-u', str(source / name), *args],
                                    cwd=target, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=1800)
            status = result.returncode
        except subprocess.TimeoutExpired:
            status = 'timeout'
    data = log.read_bytes()
    old = source / original
    record = dict(family=family, script=name, args=args, status=status,
                  seconds=round(time.monotonic()-start, 3),
                  sha256=hashlib.sha256(data).hexdigest(),
                  identical_to_original=(data == old.read_bytes()) if old.exists() else None,
                  tail=data.decode(errors='replace').splitlines()[-3:])
    (target / 'result.json').write_text(json.dumps(record, indent=2)+'\n')
    return record

if __name__ == '__main__':
    records = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        for future in as_completed([pool.submit(run, job) for job in JOBS]):
            record = future.result()
            records.append(record)
            print(json.dumps(record), flush=True)
            (OUT / 'summary.json').write_text(json.dumps(records, indent=2)+'\n')
    assert all(x['status'] == 0 for x in records)
    print('ALL_SIXTEEN_ARCHIVE_REPLAY_COMMANDS_EXIT_ZERO', flush=True)
