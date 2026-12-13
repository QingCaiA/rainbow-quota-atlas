"""Offline integrity checks and extraction. This does not run the Lean kernel."""
from pathlib import Path
import hashlib, re, os, argparse
os.chdir(Path(__file__).resolve().parent)
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--extract',action='store_true')
args=parser.parse_args()
def require(p,what):
    if not p:
        raise ValueError(what)
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
log=Path('verification/check.txt').read_text('utf8')
require(log.endswith("PASS all checks\n"),"incomplete build log")
for s in ['Source checks passed for 193 modules and 882 named public theorems and lemmas.',
          'PASS fresh compilation','PASS stable dependency prefix (173 modules)',
          'PASS transitive axiom audit for 3966 declarations',
          '3970 entries, 4 identical repeats',
          'PASS kernel replay, 193 modules, 3966 declarations, 3218 theorem declarations']:
    require(s in log,s)
inputs=dict((p,h) for h,p in re.findall(r'^([0-9a-f]{64})  (.+)$',log,re.M))
fixed=['lean-toolchain','lakefile.toml','lake-manifest.json','Replay.lean','Audit.lean','Rainbow.lean','verify.py']
src=sorted(Path('Rainbow').glob('*.lean'))
require(set(inputs)==set(fixed+[p.as_posix() for p in src]),'source closure')
for p,h in inputs.items():
    require(h==sha(p),p)
originals=set()
for name in ['upstream','stem']:
    table=Path('verification/'+name+'.tsv').read_text('utf8').splitlines()[1:]
    for line in table:
        p,h,d=line.split('\t')
        b=Path(p).read_bytes()
        blob=hashlib.sha1(('blob %d\0'%len(b)).encode()+b).hexdigest()
        require(blob==h and sha(p)==d,p)
        originals.add(p)
require(len(originals)==184,'upstream manifests')
require({p.as_posix() for p in src if not p.stem.endswith('111')}=={f for f in originals if f.startswith('Rainbow/')},'unattributed source')
audit=Path('Audit.lean').read_text('utf8')
names=re.findall(r'^#print axioms (\S+)',audit,re.M)
require(names==re.findall(r'^#check (\S+)',audit,re.M),'type/axiom lists')
require(len(names)==882 and len(set(names))==882,'name count')
for name in names:
    require("'"+name+"' " in log,name)
new=[]
idx=['file\tline\tdeclaration']
for p in src:
    if not p.stem.endswith('111'):continue
    for i,line in enumerate(p.read_text('utf8').splitlines(),1):
        m=re.match(r'^(?:lemma|theorem) (\S+)',line)
        if m:
            n='Rainbow.ArmClosure.'+m[1]
            new.append(n)
            idx.append(p.as_posix()+'\t'+str(i)+'\t'+n)
require(len(new)==107 and new==[n for n in names if n.startswith('Rainbow.ArmClosure.')],'new names')
lines=log.splitlines()
blocks=[]
for name in new:
    a=next(i for i,s in enumerate(lines) if s.startswith("'"+name+"' "))
    j=next(i for i in range(a-1,-1,-1) if re.match('^'+re.escape(name)+r'(?=[ .:]|$)',lines[i]))
    blocks.append('\n'.join(lines[j:a+1]))
for file,content in [('statements.txt','\n\n'.join(blocks)),('declarations.tsv','\n'.join(idx))]:
    p=Path('verification')/file
    if args.extract:p.write_bytes((content+'\n').encode())
    require(p.read_bytes()==(content+'\n').encode(),file)
print('PASS',len(inputs),'inputs,',len(originals),'original files,',len(names),'named results,',len(new),'new-source statements')
print('check.txt SHA-256',sha('verification/check.txt'))
