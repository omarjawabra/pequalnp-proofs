# Nine-gate residual case

These local Lean modules study the 5 by 4 residual case for circuits with
at most nine gates. They use the definitions in this repository and the
pinned Lean 4.36.0 toolchain. The results are research in progress. They do
not establish the universal nine-gate bound or settle P versus NP.

## What Lean checks

* ResidualCore.lean and PackedProgram.lean classify programs with at most
  two units of sharing and prove that word substitution evaluates them
  correctly, including shadowed names.
* ResidualWordCoverage.lean proves that closure and the three output
  obligations imply ResidualProgramTables.ProgramCoverage. Its inputs have
  seven distinct free pins, at most one NOT and at most two units of sharing.
* ResidualPool.lean proves closure of a concrete recursive enumeration.
  PoolTests.lean checks the seven raw bit patterns against the grid and
  tests repeated tags, including equal halves in a split.
* ResidualOutputs.lean enumerates a finite set using the seven pins and
  exact multiplicities of the two tags. It proves the reduction to this set.
* ResidualWitnesses.lean proves an AND/OR circuit upper bound of 13 gates
  for every one of the 100 listed representatives on the 5 by 4 one-hot
  promise. The proof checks all 20 entries for each circuit. Three of the
  witnesses use 13 gates. These are upper bounds only. Relabel.lean is
  the upstream L_meta_25464 proof with narrower imports, used to extend
  the bounds to row and column permutations.

## Comparable columns

ColumnBound.lean gives a second route to the same program coverage goal.
If two distinct columns are pointwise ordered, permute them to positions
0 and 1. The possible four-bit row masks then exclude precisely the
patterns with low two bits 01. ColumnCases.lean proves that distinct rows
can be relabeled into a five-element sublist of the twelve remaining masks.

ColumnCatalog.lean checks all 792 sublists. The twelve ColumnBlock modules
supply circuits of at most 13 gates for 790 cases. The other two, 969590
and 969639, are permutations of table 898915. This exception means only
that the argument leaves it open. No lower bound is claimed for it.

ColumnCases.bound transports this classification to all grids with
distinct rows and columns. ColumnCases.coverage reduces the remaining
structural work to proving that every relevant program gives a comparable
pair of columns and avoids the exceptional class. These implications are
checked. ColumnPolarity.lean, FirstBinding.lean and SingleBinding.lean establish
the structural condition for zero or one binding. A column that is
incomparable with the implicit column must activate the first expression
on the implicit row. Two such columns that both use that expression would
coincide. Thus at least two columns are comparable with the implicit one,
which cannot happen in the exceptional class.

For two bindings, ComparablePrograms.lean checks that a comparable pair
always exists. An incomparable column must activate the first or the
second expression on the implicit row. The final expression can read the
first binding directly at most once if the second expression also reads
it. This forces compatible responses when the second expression changes.
Each binding accounts for at most one incomparable column. Three explicit
columns therefore cannot all be incomparable with the implicit column.

The remaining hypothesis for ColumnPolarity.coverage is exceptionalCase.
It suffices to rule out a two-binding program in the orbit of 898915 or
to supply an upper bound of 13 for that orbit.

## Open proof

The remaining hypothesis of ResidualWitnesses.coverage is

```lean
∀ z ∈ ResidualOutputs.outputs, ReadOnceTables.distinctTable (ReadOnceTables.table z) →
  ResidualWitnesses.covered z
```

Lean has not verified that the list of representatives is exhaustive.
The Python enumeration and its symmetry reduction supply evidence for
this statement. They are outside the trusted proof. The next step is to
certify membership in the permutation classes for every distinct output,
using a checked, memoized enumeration or a certificate of pool closure.
Direct kernel reduction of the full recursive Finsets is likely expensive.
The broader nine-gate result remains open in this development.

## Numerical cross-check

Each bit 4*i+j represents row i and column j. Rows 0 through 3 and columns
0 through 2 are explicit pins. The omitted row and column are fixed during
the initial symmetry expansion. The final class comparison allows all row
and column permutations. Each family includes zero or one NOT. In the
two-binding families the suffix counts reads of the first binding in the
second definition. Counts overlap across families.

| Family | Tables | Distinct rows and columns | Permutation classes |
| --- | ---: | ---: | ---: |
| Plain | 18,306 | 408 | 6 |
| Single, two reads | 66,102 | 5,304 | 25 |
| Single, three reads | 71,850 | 6,864 | 35 |
| Double, zero | 229,792 | 35,160 | 96 |
| Double, one | 96,270 | 14,352 | 49 |
| Double, two | 66,246 | 5,448 | 25 |
| Union | 240,592 | 38,232 | 100 |

Allowing equal halves in binary splits adds 86 tables to the union
compared with skipping equal halves. The number of distinct-row,
distinct-column tables and the list of 100 representatives both stay the
same. The two identical tag inputs in PoolTests.lean exercise this case.

## Reproduce

From this directory, run `./verify.sh` to check the supplied Lean files.
It builds the project definitions, uses a fresh temporary directory for the
local modules, and reports axioms.
Upstream definitions emit import and naming warnings.

Optional regeneration uses Python 3.12 and a C++17 compiler. These commands
rewrite tables.json, ResidualWitnesses.lean, ColumnBlock files and ColumnCatalog.lean.

```sh
python3 enumerate_tables.py
build=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra formulas.cpp -o "$build/formulas"
python3 generate_proofs.py "$build/formulas"
python3 generate_columns.py "$build/formulas"
./verify.sh
```

The formula generator uses nine input wires. For 1039222 it shares the OR
of rows 0 and 1, and for 898914 it shares the OR of rows 1 and 2. Both
include the shared gate in the reported size.
