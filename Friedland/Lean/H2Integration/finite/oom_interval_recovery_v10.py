#!/usr/bin/env python3
"""V10 final integration adapter: retain nine already kernel-accepted grouped sources.

Only the source-generation routing is adjusted; no Lean declaration, V9
refinement, numerical pin or endpoint is changed. The nine exact original
sources are bound to run 49414993222 / artifact 16837508013.
"""
import hashlib,runpy,sys
from pathlib import Path
from oom_interval_recovery_v9 import refine_v9,DRIVER_SHA

BASELINE_PINS={'10_76': '08f69343382f3026754bcd43daade5b8b73d7a3572d7fc9ecc2083df73191cd9',
 '11_23': '20df94a06975f0089ff8a49777619a4940737e11dba9faedb68d4dff7ba107a3',
 '13_153': '117a1070056b9fcd4f65d55a5dd0b32273d84aafdb72655c66f1cc751e05f126',
 '13_258': '64b96d279aaed1739f285a2d711d533220590037d6a183ff029ca6cbe564a2af',
 '14_22': 'e3ab732c6fc6998a10ab0efdf7b3b4fdfcb3230d616d52217c2781717f97accd',
 '14_23': 'db76e9955df8b98b72a1cc2e8ca2e196715938daa37c1467de9022803e10e1b8',
 '16_20': '613cbe771a21d40997269530fe67011894c0c2cb0ea5e74efd5b56d8bbfdf8c4',
 '18_21': '1c6309e23b23e2caa1a670059b2b76dba455f3634fd56b754b4f2abc053b3c2a',
 '20_21': 'aa80d629c760760c1a40cdc51b01dc931f33acbdfa3044990bac114001573579'}
OLD_KEEP={"13_108","9_28","8_34","11_26","10_36","10_24"}

def adapted_driver(here):
    raw=(here/"split_recovery_driver.py").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==DRIVER_SHA
    s=raw.decode()
    def replace(old,new):
        nonlocal s
        assert s.count(old)==1,old
        s=s.replace(old,new)
    replace("from split_seed_modules import split_group",
            "from split_seed_modules import split_group\\nfrom oom_interval_recovery_v9 import refine_v9")
    replace("            files,chunks=split_group(name,g.read_text(),k)",
            "            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v9(files,chunks,k)")
    keep='        if k in {"13_108","9_28","8_34","11_26","10_36","10_24"}:'
    replacement=("        if k in "+repr(dict(sorted(BASELINE_PINS.items())))+":\n"
        +"            need(original_hash == "+repr(dict(sorted(BASELINE_PINS.items())))+"[k], \"baseline source differs: \"+k)\n"
        +"            generated[name]=original_hash\n"
        +"        elif k in "+repr(sorted(OLD_KEEP))+":")
    replace(keep,replacement)
    return s

def main():
    assert __debug__
    sys.setrecursionlimit(max(sys.getrecursionlimit(),20000))
    here=Path(__file__).resolve().parent
    v9=here/"oom_interval_recovery_v9.py"
    assert hashlib.sha256(v9.read_bytes()).hexdigest()=="716c347f7523045cfb10a9f1de260058d0299c758c7136e7c698748bb55154d3"
    s=adapted_driver(here)
    dst=here/"_generated_oom_interval_driver_v10.py"
    compile(s,str(dst),"exec")
    assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name="__main__")
    finally:dst.unlink(missing_ok=True)
if __name__=="__main__":main()
