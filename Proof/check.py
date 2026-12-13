"""Audit the local source set and the exact printed kernel axiom lists.
No GitHub write, API credentials or third-party verification service is needed.
ChatGPT/Codex did the technical work, directed by Willy Nilsson.
"""
from pathlib import Path
import sys, subprocess, hashlib, re, json

PINS = {'Closed.lean': '18fd87ab378673aa3847610b1d89759a9de14c1ae7e2ca0c75653f8284503ad6',
 'ClosedRelationIdeal.lean': '37d8282631cd504b3db980d93d14cf934c36b12be3c5a6de1b5976b00393f27f',
 'Extended.lean': '33cc8326147200508fc41e0a235c3f455d852a7fb0d9a2fb4477d29cc9ec30bf',
 'Fields.lean': '347ddac05b4dc912583017facf0c413cd172f93eef88d7ef7f1c975132bd7613',
 'FixedCounts.lean': '764ca0a0170078f525df4e49dae19c84e2ed783cbe58aced5d622f2eb9a4436b',
 'LICENSE-OpenAI': 'c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4',
 'LocalLogs.lean': '11b58615794cb845bd739068a0105553073b15eda537ea7e522674dd9753f3a9',
 'NormalizedRelationIdeal.lean': '3bb3ccb259a8092a3be87f48793c3ef5333d66415555f97fd99716a742c1a951',
 'PadicNonvanishing.lean': '5d9a962390c6eabbe4d47674d78f611652b20964b9d92e4251803dbcd67033c8',
 'PadicOnlyTarget.lean': '85f09ac636a6dab868e982ee5a1742f1afa09ea7b15140a927a2f22ccf9ed009',
 'Prices.lean': '9a699ffd04de59390ab76da4eaf785284c411052ca9da9422a619f1021b31381',
 'RegulatorAuditTarget.lean': '5771d22a54184649c447219792279216f1af3bd88764cdaa73e830908eb8580f',
 'RegulatorIdealTarget.lean': '447d9b2458af897aa2d0d0e68d4bc0acf77fd04234731fc64def669dc26eb341',
 'RegulatorRelationIdeal.lean': '1f7b884af1a450199b4ec166bd55ba1653f71a85a0f5a4350482563bdaa2cb7b',
 'RegulatorTarget.lean': 'cdbf403b3710c6934212d01d824c566983c48ef2bc00f68259cc0fa32acd7014',
 'Regulators.lean': '6216bcf450e81c62da80386d698b04ba98721f31c40d30710d27aa3d74c5a458',
 'ResiduePairs.lean': 'c1086bcfdbbb94f4af5d1a193377c523b87e4921994dea097d9c5ef8f4775098',
 'Scaled.lean': 'e87a1e2a530470564f7a189838edc6ee5983acdd555ac0645a2b7829cb85ecd2',
 'Transport.lean': '3519d14ff7facc76d86b536f085a666ca81afef6fd6409eb366c8fe99fbe15ce',
 'Upstream.sha256': '9d4a51fea1a7eeea676537ff7555a40b45cd2a3aa004c848f889b46912d8d8d2',
 'WeightedRelationIdeal.lean': 'e51e5b2e6ddd3cc22a3098afb32a9c7692c3c9b757ddc83b0da09c9010e9f44b',
 'lake-manifest.json': 'e24795978911a0ff922a11fd56378f31d8414a1752f7eacae53ecfeb12424640',
 'lakefile.toml': '2ec2e66babf222879a2c378d375bc7d617b9bd7bbd1da73a80290b95e812cc92',
 'lean-toolchain': 'd5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b',
 'mathlib.list': '173907e67fd7c6d740bad52730bfd0df1d1feebe21b90039a37d088d43fb5280'}

def require(cond, text):
    if not cond: raise SystemExit('FAIL '+str(text))

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def screen(s):
    # This additional screen only handles the local source dialect.
    banned = r"\b(sorry|axiom|admit|native_decide|unsafe|extern|implemented_by|run_cmd|initialize)\b|#eval\b"
    return not re.search(banned,s)

def check_sources():
    for k,v in PINS.items():
        require(digest(k)==v,k)
    for k in PINS:
        if k.endswith(".lean"): require(screen(Path(k).read_text()),k)
    for sample in ['theorem x : False := by sorry','axiom x : False','example : True := by admit',
                   'example : True := by native_decide','unsafe def x := 0']:
        require(not screen(sample),sample)
    mod = set()
    for line in Path('Upstream.sha256').read_text().splitlines():
        h,p = line.split('  ')
        require(digest(p)==h and p.startswith('OAI/NumberTheory/Transcendence/'),p)
        mod.add(p[:-5].replace('/','.'))
    require(len(mod)==859,'module count')
    require(set(p.with_suffix('').as_posix().replace('/','.') for p in Path('OAI').rglob('*.lean'))==mod,'inventory')
    seen=set()
    todo=['RegulatorIdealTarget']
    libs=set()
    while todo:
        n=todo.pop()
        if n in seen: continue
        seen.add(n)
        if n.startswith(('Mathlib.', 'Lean.', 'Std.', 'Init.')) or n=='Lean':
            if n.startswith("Mathlib."): libs.add(n)
            continue
        require(n in mod or n+'.lean' in PINS,n)
        p=Path(n.replace('.','/')+'.lean')
        todo+=re.findall(r'^[ \t]*(?:(?:public|meta|private) +)*import +(?:all +)?([^\s/]+)',p.read_text(),re.M)
    require(mod<=seen,'unreached modules')
    require(libs==set(Path('mathlib.list').read_text().splitlines()),'Mathlib direct imports')
    require(all(p[:-5] in seen for p in PINS if p.endswith('.lean')),'local imports')
    # The smaller target must not import the complex logarithm entry theorem.
    reduced=set()
    pending=['PadicOnlyTarget']
    while pending:
        name=pending.pop()
        if name in reduced: continue
        reduced.add(name)
        file=Path(name.replace('.','/')+'.lean')
        if file.exists():
            pending+=re.findall(r'^[ \t]*(?:(?:public|meta|private) +)*import +(?:all +)?([^\s/]+)',file.read_text(),re.M)
    for excluded in ['Closed', 'Transport', 'OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods']:
        require(excluded not in reduced, 'p-adic dependency boundary: '+excluded)
    require(sum(Path(name.replace('.','/')+'.lean').exists() for name in reduced)==300,
            'p-adic local/upstream closure count')
    print('P-adic-only target import boundary passed (300 local/upstream modules).')
    print('Local hashes, five negative controls, 859 upstream modules and',len(libs),'direct Mathlib imports passed.')

def check_pins():
    for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
        root=Path('.lake/packages')/p['name']
        def git(*args):
            return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
        require(git('rev-parse','HEAD')==p['rev'],p['name'])
        require(not git('status','--porcelain','--untracked-files=no'),p['name']+' tracked changes')
        print('Pinned',p['name'],p['rev'])

def reports(raw):
    names=re.findall(r'^#print axioms ([^\s]+)',Path('RegulatorIdealTarget.lean').read_text(),re.M)
    allowed={'Classical.choice','propext','Quot.sound'}
    out={}
    for m in re.finditer(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw):
        n=m[1]
        require(n not in out,'duplicate '+n)
        out[n]=set(a.strip() for a in (m[2] or '').split(',') if a.strip())
        require(out[n]<=allowed,n+' axioms '+repr(out[n]))
    require(len(names)==226 and set(names)==set(out),('reports',len(names),len(out),set(names)^set(out)))
    return sorted(set().union(*out.values()))

if __name__=="__main__":
    check_sources()
    if len(sys.argv)>1:
        check_pins()
        raw=Path(sys.argv[1]).read_text()
        print('222 local and 4 upstream declarations checked.',reports(raw))
        try: reports(raw.replace('propext','extraAxiom',1))
        except SystemExit: pass
        else: raise SystemExit('Negative control failed on axiom list')
        print('Extra axiom control rejected.')
