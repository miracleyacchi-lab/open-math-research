#!/usr/bin/env python3
"""Apply an exact, narrow adapter to the pinned existing seed recovery driver.
The generated driver lives beside its imports in a disposable checkout.
No changes to the proof declarations or to the original driver are made.
"""
import hashlib
from pathlib import Path
import runpy
import sys

def main():
    here=Path(__file__).resolve().parent
    source=(here/"recover_seed_batch.py").read_bytes()
    assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()=="603feda54bf036b1c2446c4760e62821b8a5c8a4"
    s=source.decode()
    def replace(old,new):
        nonlocal s
        if s.count(old)!=1: raise RuntimeError("changed adapter anchor: "+old[:80])
        s=s.replace(old,new)
    replace("from assemble_case import bundle","from assemble_case import bundle\nfrom split_seed_modules import split_group")
    replace('        generated[name] = sha(g)', '''        original_hash=sha(g)
        # Keep the six already verified original grouped modules unchanged.
        if k in {"13_108","9_28","8_34","11_26","10_36","10_24"}:
            generated[name]=original_hash
        else:
            files,chunks=split_group(name,g.read_text(),k)
            report.setdefault("split_cases",{})[k]={"original":original_hash,"chunks":chunks,"modules":{}}
            for m,src in files.items():
                p=work/(m+".lean")
                if m!=name and p.exists(): raise RuntimeError("split name collision "+m)
                p.write_text(src)
                generated[m]=sha(p)
                report["split_cases"][k]["modules"][m]=generated[m]''')
    replace('    def run_phase(cmd, cwd, log, seconds):', '''    cap=["sudo","-n","systemd-run","--quiet","--scope",
         "-p","MemoryMax=9G","-p","MemorySwapMax=0","-p","OOMPolicy=kill",
         "--uid="+str(os.getuid()),"--gid="+str(os.getgid()),"--"]
    carry=["/usr/bin/env"]+[k+"="+env[k] for k in
        ("PATH","HOME","ELAN_HOME","LEAN_PATH","LEAN_NUM_THREADS","OPENBLAS_NUM_THREADS",
         "OMP_NUM_THREADS","MKL_NUM_THREADS","LD_LIBRARY_PATH") if k in env]
    need(subprocess.run(cap+carry+["/usr/bin/true"],cwd=fc,env=env,
                        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0,
         "enforced memory scope unavailable; refusing heavy uncapped checks")
    report["memory_cap_gib"]=9
    def run_phase(cmd, cwd, log, seconds):''')
    replace('''        with log.open("w") as fd:
            r = subprocess.run(["timeout","--kill-after=30s",str(seconds),*cmd],
                               cwd=cwd,env=env,stdout=fd,stderr=subprocess.STDOUT)
        return dict(returncode=r.returncode, seconds=round(time.monotonic()-start,3), sha256=sha(log))''', '''        heavy=cmd[0] in ("lean","leanchecker")
        stats=log.with_suffix(log.suffix+".resources")
        wrapped=(cap+carry+["/usr/bin/time","-v","-o",str(stats),*cmd]) if heavy else cmd
        with log.open("w") as fd:
            r=subprocess.run(["timeout","--kill-after=30s",str(seconds),*wrapped],
                             cwd=cwd,env=env,stdout=fd,stderr=subprocess.STDOUT)
        result=dict(returncode=r.returncode,seconds=round(time.monotonic()-start,3),sha256=sha(log))
        if stats.is_file():
            m=re.search(r"Maximum resident set size \\(kbytes\\):\\s*(\\d+)",stats.read_text(errors="replace"))
            if m: result["maxrss_kib"]=int(m.group(1))
            result["resources_sha256"]=sha(stats)
        if r.returncode:
            print("Check failed",cmd[0],log.name,"exit",r.returncode,flush=True)
        return result''')
    dst=here/"_generated_split_recovery.py"
    compile(s,str(dst),"exec")
    if dst.exists(): raise FileExistsError(dst)
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst)
        runpy.run_path(str(dst),run_name="__main__")
    finally:
        dst.unlink(missing_ok=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    main()
