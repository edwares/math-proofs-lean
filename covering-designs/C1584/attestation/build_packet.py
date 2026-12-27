"""Write a reproducible private source and evidence packet, without project objects."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,zipfile

ROOT=Path(__file__).resolve().parents[1]

def inputs():
    fixed=['LICENSE','check_size.py','formal/lake-manifest.json','formal/lakefile.toml',
           'formal/lean-toolchain','upstream/check_lean.lean','records/clean-build.tsv']
    fixed+=['benchmark/'+f for f in (
        'clean.py clean_records.py verify_result.py orbits.py other.py all_sides.py mask_series.py '
        'trace_counts.py KernelGroup.lean KernelReuse.lean replay_group.py replay_all.py '
        'replay_records.py C1584Expected.lean ResultAudit.lean.in final_audit.py').split()]
    fixed+=['attestation/'+f for f in ('README.md','inspect_evidence.py','reproduce.sh','build_packet.py')]
    record=json.loads((ROOT/'records/clean/closure.json').read_text())
    fixed+=['formal/'+m.replace('.','/')+'.lean' for m in record['build_records']]
    for folder in ['records/clean','records/replay']:
        for p in (ROOT/folder).rglob('*'):
            if p.is_file():
                fixed.append(p.relative_to(ROOT).as_posix())
    if len(set(fixed))!=len(fixed):
        raise ValueError('duplicate file')
    for name in sorted(fixed):
        p=ROOT/name
        if not p.is_file() or p.is_symlink() or '.lake' in p.parts or p.suffix in ('.olean','.ir','.pyc'):
            raise ValueError(name)
        yield name,p.read_bytes()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    dest=parser.parse_args().archive.resolve()
    subprocess.run([sys.executable,'-B',str(ROOT/'attestation/inspect_evidence.py')],check=True)
    entries=dict(inputs())
    entries['README.md']=entries['attestation/README.md']
    entries['SHA256SUMS.packet']=''.join(
        hashlib.sha256(data).hexdigest()+'  '+name+'\n' for name,data in sorted(entries.items())).encode()
    with zipfile.ZipFile(dest,'x') as z:
        for name,data in sorted(entries.items()):
            info=zipfile.ZipInfo('C1584-private-replay/'+name,(2026,12,24,0,0,0))
            info.create_system=3
            info.external_attr=0o100600<<16
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    with zipfile.ZipFile(dest) as z:
        if z.testzip() is not None or len(z.infolist())!=len(entries):
            raise ValueError('ZIP integrity failure')
    print(hashlib.sha256(dest.read_bytes()).hexdigest(),dest,dest.stat().st_size,'bytes',len(entries),'entries')

if __name__=='__main__':
    main()
