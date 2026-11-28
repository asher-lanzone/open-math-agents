from pathlib import Path
from sys import argv


def digitsum(x):
    return sum(map(int, str(x)))


def member(x):
    y = x
    steps = 0
    while (s := digitsum(y)) > 1 and y % s == 0:
        y //= s
        steps += 1
    return steps > 0 and steps+2 == len(str(x)) and y in range(19, 92, 9)


def clean_members():
    row = list(range(19, 92, 9))
    k = 0
    while row:
        print('clean depth', k, 'survivors', len(row))
        for x in row:
            if member(x):
                yield x
        k += 1
        row = [y for x in row for s in range(2, 9*(k+4)+1)
               if s != 10 and digitsum(y := x*s) == s
               and y < 10**k*(2500 if y%9 == 1 else 140 if y%3 == 0 else 500)]
    print('clean depth', k, 'survivors', len(row))


seeds = sorted(set(clean_members()) | {10*r for r in range(19, 92, 9)})
seeds = [x for x in seeds if x%10 or not member(x//10)]
assert len(seeds) == 179
assert seeds[-2:] == [9723402, 74401740]
print('primitive seeds', len(seeds), 'last three', seeds[-3:])
if len(argv) == 2:
    printed = sorted(int(f[1]) for line in Path(argv[1]).read_text().splitlines()
                     if len(f := line.split()) == 3 and f[0] == '0')
    assert seeds == printed
    print('All 179 seeds match the supplied table.')
