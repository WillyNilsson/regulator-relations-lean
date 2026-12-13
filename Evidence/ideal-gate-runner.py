"""Run the v1.3 delta gates and preserve exact source-bound receipts."""
from pathlib import Path
import datetime, hashlib, json, os, resource, subprocess, sys, time
ROOT=Path(__file__).resolve().parent
BUILD=ROOT.parent/'build'/'Proof'
BIN=ROOT.parents[2]/'runtime'/'elan434'/'toolchains'/'leanprover--lean4---v4.34.1'/'bin'
ENV=os.environ.copy()
ENV.update(ELAN_HOME=str(ROOT.parents[2]/'runtime'/'elan434'),LEAN_NUM_THREADS='2')
ENV['PATH']=str(BIN)+os.pathsep+ENV['PATH']
NEW=['WeightedRelationIdeal','RegulatorRelationIdeal','NormalizedRelationIdeal','ClosedRelationIdeal','RegulatorIdealTarget']
def snapshot():
    files=sorted(BUILD.rglob('*.lean'))
    files=[p for p in files if '.lake' not in p.parts]
    files += [BUILD/n for n in ['check.py','replay.sh','lakefile.toml','lean-toolchain','lake-manifest.json','mathlib.list','Upstream.sha256','LICENSE-OpenAI']]
    out={p.relative_to(BUILD).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}
    digest=hashlib.sha256(''.join(f'{h}  {n}\n' for n,h in out.items()).encode()).hexdigest()
    return out,digest
mode=sys.argv[1]
assert mode in {'build','kernels'}
before,digest=snapshot()
start=time.monotonic();started=datetime.datetime.now(datetime.timezone.utc).isoformat();results=[]
log=ROOT/f'ideal-{mode}.log'
commands=[['lake','build']] if mode=='build' else [['lake','env','leanchecker','-v',n] for n in NEW]
with log.open('w') as f:
    for cmd in commands:
        f.write('COMMAND: '+' '.join(cmd)+'\n');f.flush()
        tick=time.monotonic()
        p=subprocess.run(cmd,cwd=BUILD,env=ENV,stdout=f,stderr=subprocess.STDOUT)
        result={'command':cmd,'exit_code':p.returncode,'seconds':round(time.monotonic()-tick,3)}
        results.append(result);f.write('RESULT: '+json.dumps(result)+'\n');f.flush()
        print(json.dumps(result),flush=True)
        if p.returncode:break
    if mode=='build' and all(r['exit_code']==0 for r in results):
        trace=json.loads((BUILD/'.lake/build/lib/lean/RegulatorIdealTarget.trace').read_text())
        target=ROOT/'ideal-targets.txt'
        target.write_text('\n'.join(item['message'] for item in trace['log'] if item['level']=='info')+'\n')
        cmd=['python3','-B','check.py',str(target)]
        f.write('COMMAND: '+' '.join(cmd)+'\n');f.flush();tick=time.monotonic()
        p=subprocess.run(cmd,cwd=BUILD,env=ENV,stdout=f,stderr=subprocess.STDOUT)
        result={'command':cmd,'exit_code':p.returncode,'seconds':round(time.monotonic()-tick,3)}
        results.append(result);f.write('RESULT: '+json.dumps(result)+'\n');f.flush()
        print(json.dumps(result),flush=True)
        traces={n:json.loads((BUILD/f'.lake/build/lib/lean/{n}.trace').read_text()) for n in NEW}
        (ROOT/'ideal-build-traces.json').write_text(json.dumps(traces,indent=2)+'\n')
after,after_digest=snapshot()
receipt={'schema':1,'stage':mode,'started_utc':started,'ended_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'seconds':round(time.monotonic()-start,3),'peak_child_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
 'results':results,'exit_code':next((r['exit_code'] for r in results if r['exit_code']),0),
 'source_unchanged':before==after,'source_digest_sha256':digest,'source_sha256':before,
 'full_fresh_import_replay':False,'new_modules':NEW,'ordinary_kernel_scope':'new local modules against compiled imports; original fourteen checked in v1.2'}
if before!=after:receipt['exit_code']=99
(ROOT/f'ideal-{mode}.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='source_sha256'}),flush=True)
sys.exit(receipt['exit_code'])
