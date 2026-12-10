"""Exhaustive binary linear-algebra verification. Run with standard Python 3.10 or later."""
import json

def basis(rows):
    piv = {}
    for row in rows:
        while row and row.bit_length() in piv:
            row ^= piv[row.bit_length()]
        if row:
            piv[row.bit_length()] = row
    return list(piv.values())

def kernel_support(rows, side, full):
    # Images are full truth vectors. Eliminate on the branch only and collect
    # all points distinguished from it by at least one vanishing function.
    piv, support = {}, 0
    for row in rows:
        while row & side:
            j = (row & side).bit_length()
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
        else:
            support |= row
    assert not (support & side) and support <= full
    return support

def mul(a,b,mod):
    n = mod.bit_length()-1
    v = 0
    while b:
        if b&1: v ^= a
        b >>= 1
        a <<= 1
        if a>>n: a ^= mod
    return v

def pw(a,i,m):
    v = 1
    while i:
        if i&1: v = mul(v,a,m)
        a = mul(a,a,m)
        i >>= 1
    return v

def fiber():
    m = 0x25
    g = lambda v: ((v & (v>>1)) ^ ((v>>2) & (v>>3))) & 1
    words = [sum(g(x^mul(a,pw(x,3,m),m)^mul(b,pw(x,5,m),m)) << (x-1)
                 for x in range(1,32)) for a in range(32) for b in range(32)]
    assert len(set(words)) == len(words)
    full = (1<<1024)-1
    cols = [sum(((w>>i)&1)<<a for a,w in enumerate(words)) for i in range(31)]
    bits = [sum(((a>>i)&1)<<a for a in range(1024)) for i in range(10)]
    r1 = basis([full]+cols)
    rows = [full]
    result=[]
    for d in (1,2,3):
        rows = basis(v&w for v in rows for w in r1)
        nbits = [0]*1024
        fullread = sum(len(basis(rows+[b]))==len(rows) for b in bits)
        both = 0
        perbit = []
        for bit in bits:
            distinguish = kernel_support(rows, bit, full) | kernel_support(rows, full^bit, full)
            both += distinguish == full
            perbit.append(distinguish.bit_count())
            for i in range(1024): nbits[i] += distinguish>>i & 1
        result.append(dict(degree=d,span=len(rows),static_bits=fullread,pointwise_complete_bits=both,
                           recognized_per_bit=perbit,plants_with_all_bits=nbits.count(10),
                           plants_by_number_recognized=[nbits.count(i) for i in range(11)]))
    assert [r['span'] for r in result] == [26,326,848]
    assert [r['static_bits'] for r in result] == [0,0,10]
    # A second calculation in the dual space. It never computes a kernel
    # function or its support and its rows are indexed by distinct plants.
    features=[]
    for w in words:
        v=1|(w<<1); shift=32
        for i in range(30):
            if w>>i&1:v|=(w>>(i+1))<<shift
            shift+=30-i
        features.append(v)
    for i in range(10):
        for bit in (0,1):
            side=[a for a in range(1024) if (a>>i)&1==bit]
            piv={v.bit_length():v for v in basis(features[a] for a in side)}
            for a in range(1024):
                v=features[a]
                while v and v.bit_length() in piv:v^=piv[v.bit_length()]
                assert (v==0) == (((a>>i)&1)==bit)
    assert [r['plants_with_all_bits'] for r in result]==[0,1024,1024]
    return result

if __name__=='__main__':
    print(json.dumps(fiber(),indent=2))
