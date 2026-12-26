"""Optional rebuild of both papers, with optional font-directory arguments."""
import os, sys
from pathlib import Path
os.environ.setdefault('RAYON_NUM_THREADS','1')
import typst

def compile_papers():
    paper=Path(__file__).resolve().parents[1]/'paper'
    sources=sorted(paper.glob('*-HJ-Yeo.typ'))
    if len(sources)!=2:
        raise ValueError('Both language sources must be present.')
    for src in sources:
        pdf,warnings=typst.compile_with_warnings(str(src),root=str(paper),font_paths=sys.argv[1:],timestamp=1798243200)
        if warnings:
            raise RuntimeError('Check font availability and Typst warnings. '+str(warnings))
        src.with_suffix('.pdf').write_bytes(pdf)
        print(src.stem,len(pdf),'bytes')

if __name__=='__main__':compile_papers()
