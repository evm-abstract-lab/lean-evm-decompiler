import bisect, collections, pathlib, struct, subprocess, sys

binary = pathlib.Path(sys.argv[1]).resolve()
stacks = pathlib.Path(sys.argv[2])
ranges = []
for line in pathlib.Path(str(stacks) + '.maps').read_text().splitlines():
    bits = line.split()
    if len(bits) < 6:
        continue
    lo, hi = [int(x, 16) for x in bits[0].split('-')]
    ranges.append((lo, hi, int(bits[2], 16), bits[-1]))
base = min(lo - offset for lo, hi, offset, name in ranges if name == str(binary))
symbols = []
for line in subprocess.check_output(['nm', '-n', '--defined-only', str(binary)], text=True).splitlines():
    fields = line.split(maxsplit=2)
    if len(fields) == 3 and fields[1] in ('t', 'T', 'w', 'W'):
        symbols.append((int(fields[0], 16), fields[2]))
keys = [p for p, n in symbols]

def name_at(address):
    if not address:
        return None
    for lo, hi, offset, name in ranges:
        if lo <= address < hi:
            if name == str(binary):
                pos = bisect.bisect_right(keys, address - base) - 1
                return symbols[pos][1] if pos >= 0 else '?'
            return pathlib.Path(name).name
    return '?'

raw = stacks.read_bytes()
inclusive, leaf = collections.Counter(), collections.Counter()
rows = []
width = 96 * 8
for offset in range(0, len(raw) - width + 1, width):
    names = [name_at(p) for p in struct.unpack_from('<96Q', raw, offset) if p]
    # Discard the profiler itself and libc's signal trampoline, retaining the
    # interrupted native frame even if it is a runtime allocation function.
    names = names[2:]
    if not names:
        continue
    rows.append(names)
    inclusive.update(set(names))
    leaf.update(names[:1])
count = len(rows)
print('diagnostic samples', count)
for heading, totals in [('inclusive (overlapping)', inclusive), ('leaf', leaf)]:
    print(heading)
    for name, value in totals.most_common(70):
        print(f'{value:6d} {100*value/max(1,count):6.2f}% {name}')
print('grouped inclusive (overlapping)')
for term in ('analyzePrepared', 'transferBlock', 'stepCore', 'stepWithBody', 'runTransfer',
             'enterBlock', 'bindRegions', 'cachedArrivals', 'FactIndex', 'ByteGuardQuery',
             'ByteGuardPrefix', 'CooperativeRange_distinct', 'ByteOrder', 'commonState',
             'projectComponent', 'retireBlockBindings', 'mergePlans', 'RangeFlow',
             'discoverRegionSlots', 'publishRegionPhis'):
    value = sum(any(term in str(name) for name in row) for row in rows)
    print(f'{value:6d} {100*value/max(1,count):6.2f}% {term}')
