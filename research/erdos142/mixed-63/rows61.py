"""Sparse bounded-prefix instance with row permutation constraints."""
from itertools import combinations
from pathlib import Path
import sys
from finite_progressions import generate

P = 61
K, N, BUDGET = P + 2, P * (P + 1) + 3, P + 1


def row_formula():
    top, clauses = generate(K, N, BUDGET, (1, 2, 3, 4, 5))
    for i in range(1, K + 1):
        clauses.append([-(N + 1 - i), *range(1, i + 1)])
    for d in (7, 9, 61):
        for start in range(1, N - (K - 1) * d + 1):
            clauses.append(list(range(start, start + K * d, d)))
    rows = N // K
    dirty = list(range(top + 1, top + 1 + rows))
    top += rows
    clauses.extend([-a, -b, -c] for a, b, c in combinations(dirty, 3))
    for d in (2, 3, 4, 5, 6, 7, 8, 9):
        residue = []
        for i in range(rows):
            row = list(range(top + 1, top + d + 1))
            top += d
            residue.append(row)
            for point in range(1 + i * K, 1 + (i + 1) * K):
                clauses.append([-point, row[point % d]])
            for a, b in combinations(row, 2):
                clauses.append([dirty[i], -a, -b])
        for i in range(rows - d + 1):
            top += 1
            clean = top
            clauses.append([*dirty[i:i + d], clean])
            for r in range(d):
                clauses.append([-clean, *(residue[j][r] for j in range(i, i + d))])
                for a, b in combinations(range(i, i + d), 2):
                    clauses.append([-clean, -residue[a][r], -residue[b][r]])
                if i + d < rows:
                    clauses.append([-clean, dirty[i + d], -residue[i][r], residue[i + d][r]])
                    clauses.append([-clean, dirty[i + d], residue[i][r], -residue[i + d][r]])
    return top, clauses


if __name__ == "__main__":
    top, clauses = row_formula()
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="\n") as file:
        print("p cnf", top, len(clauses), file=file)
        for clause in clauses:
            print(*clause, 0, file=file)
    print(top, len(clauses))
