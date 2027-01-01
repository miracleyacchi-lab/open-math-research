"""Run each proof checker in its own interpreter and match the published logs."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent/'odd-support-20270102'
if not __debug__:
    raise RuntimeError('Assertions required')


def reproduce(folder,name,reference=None):
    result = subprocess.run([sys.executable,'-E','-s',str(folder/(name+'.py'))],
                            capture_output=True, cwd=folder, text=True)
    if result.returncode:
        print(result.stderr)
        raise RuntimeError(name)
    assert result.stdout==(folder/((reference or name)+'.txt')).read_text()
    assert result.stdout.endswith('OK\n')
    print(name, 'OK',flush=True)


if __name__=='__main__':
    # Files in the same folder must also be importable.
    for name in ['verify','continuation','sharpen']:
        reproduce(prior,name,'counts' if name=='verify' else name)
    for name in ['parents','pair','count','outside','three','rare','seed23',
                 'eleven','robust','columns','seven','simples']:
        reproduce(here,name)
