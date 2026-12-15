"""Inspect declared axiom and theorem names in the exact Lean 4.35 export.
This checks metadata. The type check is separate, as is proof replay.
"""
from pathlib import Path
import sys
import json

def inspect(path):
    wanted={'SarnakClosure.sarnak', 'SarnakClosure.weighted_concentration',
            'SarnakClosure.ordinary', 'SarnakClosure.even_correlations',
            'SarnakClosure.mobius_even', 'LFunction_ne_zero_of_half_lt_re'}
    axioms = []
    names = {0:''}
    hits=set()
    def label(i):
        parts = []
        while i:
            i, x = names[i]
            parts.append(x)
        return '.'.join(reversed(parts))
    # Every record in this version of Lean's native exporter occupies one line.
    with Path(path).open('rb') as source:
        header=json.loads(next(source))["meta"]
        print(header)
        if header["format"]["version"] != "3.1.0" or header["lean"]["version"]!="4.35.0":
            raise ValueError('Unexpected exporter version')
        for line in source:
            if line.startswith(b'{"in":'):
                obj=json.loads(line)
                v=obj.get('str',obj.get('num'))
                names[obj['in']]=(v['pre'],v['str'] if 'str' in v else str(v['i']))
            elif line.startswith(b'{"axiom":'):
                entry=json.loads(line)['axiom']
                axioms.append(label(entry['name']))
                if entry['isUnsafe']:
                    raise ValueError('Unsafe axiom')
            elif line.startswith(b'{"thm":'):
                entry=json.loads(line)['thm']
                name=label(entry['name'])
                if name in wanted:
                    hits.add(name)
                    print('Theorem',name,'type',entry['type'],'proof',entry['value'])
            elif b'"axiom":' in line or b'"thm":' in line:
                raise ValueError('Unexpected export record encoding')
    print('Axiom records', sorted(axioms))
    if wanted!=hits or sorted(axioms)!=['Classical.choice','Quot.sound','propext']:
        raise ValueError('Missing theorems or extra axioms')
    print('Both conclusions and all four intermediate results present. Only the three expected axiom records.')

if __name__=='__main__':
    inspect(sys.argv[1] if len(sys.argv)>1 else 'build/Sarnak.ndjson')
