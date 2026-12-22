"""Small reproducible examples. Run from this directory on trusted inputs."""
from deterministic import encode,decode
from direct_spectrum import reconstruct_public


def show(label,text,literal=False):
    stats = {}
    data = encode(text,stats)
    assert decode(data)==text
    if literal:
        assert reconstruct_public(data)==text
    print(label,len(text),stats['header_and_base'],stats['regular'],
          stats['bits'],len(data),stats['seed'])


if __name__=='__main__':
    print('case n header_and_base regular_bits total_bits padded_bytes index')
    show('flanked',(1,2)*32+(3,)*24+(1,2)*32,True)
    show('constant',(1,)*512)
    show('alternating',(1,2)*512)
    show('period7',(1,2,3,1,1,1,3)*150)
    show('Thue-Morse',tuple(1+i.bit_count()%2 for i in range(256)))
