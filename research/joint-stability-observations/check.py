"""Independent enumeration of the four-contract example.

The substitute law says that, for a given contract, the sets of other
available contracts under which it is accepted form a downset. Enumerate
those four downsets independently, then discard any violations of LAD.
"""
from itertools import product


def subset(s, t):
    return s & t == s


def others(menu, j):
    return (menu & ((1 << j) - 1)) | ((menu >> (j + 1)) << j)


ideals = [
    I
    for I in range(1 << 8)
    if all(
        I >> y & 1
        for x, y in product(range(8), repeat=2)
        if I >> x & 1 and subset(y, x)
    )
]
supersets = [[t for t in range(16) if subset(s, t)] for s in range(16)]
proposals = (2, 4, 8)
menus = (6, 12, 10)
signatures = set()
legal = incumbent = 0
for rules in product(ideals, repeat=4):
    choice = [
        sum(1 << j for j, I in enumerate(rules)
            if S >> j & 1 and I >> others(S, j) & 1)
        for S in range(16)
    ]
    if any(choice[s].bit_count() > choice[t].bit_count()
           for s, ts in enumerate(supersets) for t in ts):
        continue
    legal += 1
    if choice[1] != 1:
        continue
    incumbent += 1
    accepts = sum(1 << j for j, v in enumerate(proposals) if choice[1 | v] & v)
    fixes = sum(1 << j for j, m in enumerate(menus) if choice[m] == m)
    signatures.add((accepts, fixes))

verdicts = []
for data in range(8):
    fit = any(a & b == 0 and (u & v) & data == data
              for (a, u), (b, v) in product(signatures, repeat=2))
    colorable = any(
        all((B & edge).bit_count() == 1 for j, edge in enumerate((3, 6, 5))
            if data >> j & 1)
        for B in range(8)
    )
    if fit != colorable:
        raise SystemExit(f"mismatch on dataset {data}")
    verdicts.append(fit)
if verdicts != [True] * 7 + [False]:
    raise SystemExit(f"unexpected classifications: {verdicts}")
print(f"{len(ideals)**4} candidate rules, {legal} legal, {incumbent} fix incumbent; "
      f"{len(signatures)} signatures. Every proper triangle subfamily fits; full triangle does not.")
