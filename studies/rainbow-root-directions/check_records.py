"""Reconcile recorded proof hashes, declarations and pinned source identities."""
from pathlib import Path
import re, csv, hashlib

base = Path(__file__).resolve().parent
evidence = base / 'verification'
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    return p.read_text(encoding='utf-8')
def check(condition, message):
    if not condition:
        raise ValueError(message)
def check_hashes(root, text, minimum):
    pairs = re.findall(r'^([0-9a-f]{64})  (.+)$',text,re.M)
    check(len(pairs) >= minimum, 'truncated inventory')
    for value, file in pairs:
        path = (root/file).resolve()
        check(root in path.parents and digest(path) == value, file)
    return len(pairs)

log = read(evidence/'check.txt')
check(log.rstrip().endswith('PASS all checks'), 'unfinished run')
for tag in ('PASS fresh compilation', 'PASS transitive axiom audit', 'PASS kernel replay'):
    check(tag in log,tag)
check(read(evidence/'statements.txt').strip() in log, 'statement extraction')
forbidden = ('sorryAx','Lean.ofReduceBool','Lean.ofReduceNat','PANIC','uncaught exception','error:','warning:')
check(not any(s in log for s in forbidden), 'unexpected output')
modules = len(list((base/'Rainbow').glob('*.lean')))+1
proof_inputs = check_hashes(base,log,modules+6)
legacy = check_hashes(base,read(evidence/'inherited.sha256'),35)
check_hashes(base/'smoke',read(evidence/'smoke.txt'),7)
table = list(csv.DictReader(read(evidence/'index.tsv').splitlines(),delimiter='\t'))
all_theorems = re.findall(r'^#print axioms (\S+)',read(base/'Audit.lean'),re.M)
check(set(d['declaration'] for d in table)=={s for s in all_theorems if s.startswith('Rainbow.Directions.')}, 'public index')
for row in table:
    line = read(base/row['file']).splitlines()[int(row['line'])-1]
    check(row['declaration'].removeprefix('Rainbow.Directions.') in line,line)
for name in all_theorems:
    check("'"+name+"'" in log,name)
for row in csv.DictReader(read(evidence/'upstream.tsv').splitlines(),delimiter='\t'):
    for column in ('head','tree'):
        check(re.fullmatch('[0-9a-f]{40}',row[column]), 'invalid upstream digest')
print('PASS',modules,'modules,',proof_inputs,'pinned inputs,',legacy,'inherited files,',
      len(all_theorems),'named theorems and lemmas,',len(table),'in the new index')
