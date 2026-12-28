from pathlib import Path as P
import sys,os,json,re,time,shutil,hashlib,fcntl,subprocess as S,resource
D=P(__file__).resolve().parent; W=D.parents[2];B=W/'restored-h3-1227';src=next(D.glob('TheActualNative*.lean'));n=src.stem;H=lambda b:hashlib.sha256(b).hexdigest();v=D/('check-'+H(src.read_bytes())[:15]);decls=['every_numerically_sufficient_equal_stock_hits_the_original_two_bill_table', 'the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills', 'on_every_ordered_rectangular_format_divisibility_of_the_native_critical_rank_by_the_last_axis_is_already_a_true_two_bill_hit', 'every_ordered_rectangular_format_whose_critical_rank_is_divisible_by_its_last_axis_has_its_true_original_grid', 'both_original_rank_225_and_original_rank_318_have_actual_fixed_marks_complex_grid'];ns='RectangularH3.Backwards107.YearEnd.ExactEqualStockHitDec28.';base=(W/'finite-high-1227/dec28-fa143-external-physical-intake/exact-284e7c5b-fa212-fa143/cold/physical.path').read_text().strip();env=dict(os.environ,PATH=str(B/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],LEAN_PATH=str(v)+':'+base,LEAN_KERNEL_PATH=str(v)+':'+base);le=['lean','-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false'];obj=v/(n+'.olean');a=v/'ExactSourceEqualStockDec28.lean';out={};resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864));assert not v.exists(),'no duplicate effort';v.mkdir();a.write_text('import '+n+'\n'+'\n'.join('#check @'+ns+nm+'\n#print axioms '+ns+nm for nm in decls)+'\n');(v/'physical.path').write_text(env['LEAN_PATH']+'\n')
for key,cmd in [('strict',le+['-o',str(obj),src.name]),('type-3axioms',le+[str(a)]),('independentK',['leanchecker','-v',n])]:
 with (B/'lean.lock').open('ab')as lk:
  while True:
   fcntl.flock(lk,fcntl.LOCK_EX)
   if int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000 and shutil.disk_usage(D).free>=800*1048576:break
   fcntl.flock(lk,fcntl.LOCK_UN);time.sleep(15)
  when=time.monotonic();log=v/(key+'.log')
  with log.open('xb')as f:z=S.run(['timeout','55',*cmd],cwd=D,env=env,stdout=f,stderr=S.STDOUT)
  b=log.read_bytes();out[key]=dict(seconds=round(time.monotonic()-when,3),exit=z.returncode,sha256=H(b));print(key,out[key],flush=True);(v/'checks.json').write_text(json.dumps(out,indent=2)+'\n');
  if z.returncode:print(b[-1350:].decode(),flush=True);sys.exit(z.returncode)
  assert not any(x in b for x in [b'sorryAx',b'error:',b'PANIC']);
  if key=='type-3axioms':assert all((ns+nm).encode()in b for nm in decls);assert {x.strip()for t in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',b.decode())for x in t.split(',')}<={'propext','Classical.choice','Quot.sound'}
  if key=='independentK':assert ('replaying '+n).encode()in b
 if key!='independentK':time.sleep(8)
(D/'accepted.json').write_text(json.dumps(dict(module=n,source=H(src.read_bytes()),raw=H(obj.read_bytes()),checks=out,decls=decls,no_official_credit=True,full_offline=False),indent=2)+'\n')
