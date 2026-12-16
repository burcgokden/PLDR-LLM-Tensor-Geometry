"""Fetch the pinned public artifacts for the response and substitution experiments. No model code is loaded."""
from pathlib import Path
import hashlib
import json
import subprocess

def retrieve(url, dst, expected):
    dst=Path(dst)
    dst.parent.mkdir(parents=True,exist_ok=True)
    def sha(f):
        with open(f,'rb') as inp:
            return hashlib.file_digest(inp,'sha256').hexdigest()
    if dst.exists():
        if sha(dst)!=expected:
            raise ValueError(f"Existing file has a different hash: {dst}")
        return
    tmp=dst.with_name(dst.name+'.partial')
    if tmp.exists():
        raise FileExistsError(tmp)
    subprocess.run(['curl','--proto','=https','--proto-redir','=https','--retry','2',
                    '-fsSL',url,'--output',str(tmp)],check=True)
    if sha(tmp)!=expected:
        raise ValueError(f"Downloaded file has a different hash: {tmp}")
    tmp.rename(dst)
    print('Verified',dst)

if __name__=='__main__':
    records=json.loads(Path('sources.json').read_text())
    for record in records:
        retrieve(record['url'],record['path'],record['sha256'])
