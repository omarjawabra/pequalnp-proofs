# Nine-gate residual case

## Checked circuit result

[CircuitPruning.lean](CircuitPruning.lean) proves `CircuitExtraction.residual`.
A 5 by 5 Boolean table has an AND/OR representation of at most **14 gates**
on the one-hot promise under the following hypotheses.

* A circuit satisfying the repository's `FanInTwo` definition represents the
  table with at most nine gates.
* At most seven of the ten input pins are reachable from its output.
  [CircuitBound.lean](CircuitBound.lean) defines `rawPins` by following
  gate inputs backwards. NOT uses only its first operand. A reference to
  a nonexistent wire contributes no input pin.
* The table or its transpose contains a 5 by 4 subtable whose rows are
  pairwise distinct and whose columns are pairwise distinct.

The theorem allows any number of NOT gates within the nine-gate budget.
[CircuitExample.lean](CircuitExample.lean) applies it to a nine-gate
circuit with two NOTs, an ignored second NOT operand and an out-of-range
read. The proof checks the example against all 25 promised inputs.

The bound for arbitrary nine-gate circuits remains open here. Cases with
more than seven reachable pins or without the stated subtable need further
work. This result does not settle P versus NP.

## From circuits to programs

1. [GatePruning.lean](GatePruning.lean) and [CircuitPruning.lean](CircuitPruning.lean)
   eliminate constant operands while keeping wire numbers fixed. An unused
   gate can be replaced with a copy of input zero. The output of a circuit
   with the required distinct profiles must vary.
2. [CircuitExtraction.lean](CircuitExtraction.lean) works backwards from
   the output. It drops unused gates, substitutes single-use wires and
   introduces bindings for repeated uses. [WireSharing.lean](WireSharing.lean)
   also replaces repeated raw inputs by live bindings. The number of
   distinct raw pins plus extra reads plus NOT gates is at most the
   circuit size plus one.
3. [PinLabels.lean](PinLabels.lean) proves that the distinct profiles
   require at least four row pins and three column pins. Seven pins
   therefore force the exact split. It constructs labels and proves the
   original table factors through a 5 by 4 program table.
4. With no NOT gates the original circuit is already monotone. One NOT
   leaves at most two extra reads, covered by the structural proof below.
   Two or more NOTs leave at most one extra read.
   [SingleUnrestricted.lean](SingleUnrestricted.lean) handles the latter
   case for arbitrary negation placement. If the output depends on the
   shared bit at the implicit row, every row responds in the same direction
   or is constant in that bit. Otherwise every column incomparable with
   the implicit column gives the same output vector. Distinctness allows
   at most one such column.
5. [CircuitBound.lean](CircuitBound.lean) combines these cases and uses
   the one-hot relabeling lemma to duplicate a column. [SquareLift.lean](SquareLift.lean)
   handles transposition.

## Checked program result

[ProgramCoverage.lean](ProgramCoverage.lean) proves
`ResidualProgramTables.programCoverage`. For a program in the seven-pin
residual class with distinct rows and columns, its 5 by 4 table has an
AND/OR representation of at most **13 gates** on the one-hot promise.
[SquareLift.lean](SquareLift.lean) checks the corresponding **14-gate**
bound after duplicating one column and permuting the rows and columns,
including the transposed case.

The hypotheses are explicit in `ResidualProgramTables.upper`. Each free
pin occurs once and is labeled bijectively by one of four explicit row
indicators and three explicit column indicators. The other row and column
are implicit. Bindings are live, with at most two extra reads in total.
There is at most one NOT gate. The grid must have distinct rows and
distinct columns. The index restrictions are inherited from the circuit
reduction. The gate bounds use the repository's `RepSizeAtMost` definition.

## Structural proof

[ColumnBound.lean](ColumnBound.lean) reduces the gate bound to two structural properties.
If two distinct columns are pointwise ordered, permute them to positions
0 and 1. The possible four-bit row masks then exclude precisely the
patterns with low two bits 01. ColumnCases.lean proves that distinct rows
can be relabeled into a five-element sublist of the twelve remaining masks.

ColumnCatalog.lean checks all 792 sublists. The twelve ColumnBlock modules
supply circuits of at most 13 gates for 790 cases. The other two, 969590
and 969639, are permutations of table 898915. No circuit lower bound is
claimed for this exceptional table.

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

## Excluding the exceptional table

1. RowActivation.lean checks the same activation argument on the row
   axis. Orbit.lean checks the possible placements of incomparable rows
   and columns in table 898915. Its two axes each require two different
   bindings to account for these placements.
2. Ports.lean and Cross.lean align the two pairs with the first and
   second bindings. The equalities at their intersections force the
   specific entries in `Orbit.pattern`.
3. SilentPins.lean and MixedCell.lean show that the intermediate signals
   are both false at the critical cell. This identifies which changes
   must be caused by direct inputs to the last expression.
4. NotCut.lean separates inputs under the single NOT from all remaining
   inputs. Its `oneFall` lemma rules out two decreases under explicit
   monotonicity conditions on the four environments. ExcludeOrbit.lean
   verifies those conditions and derives a contradiction.
5. ProgramCoverage.lean discharges the last hypothesis of
   `ColumnPolarity.coverage`. Its proof uses the 792 checked sublists
   and does not require the Python enumeration or any assertion that
   the 100 numerical representatives exhaust the program outputs.

## Independent enumeration route

ResidualCore.lean defines expressions, live bindings and sharing.
PackedProgram.lean checks word substitution, including shadowed names.
ResidualWordCoverage.lean, ResidualPool.lean and ResidualOutputs.lean
give a separate route through closure of a recursive pool. PoolTests.lean
checks the seven raw patterns and repeated tags. ResidualWitnesses.lean
checks all 100 concrete representatives, three with 13-gate witnesses.
Relabel.lean adapts the upstream L_meta_25464 proof with narrower imports.
The enumerator's claim of exhaustiveness remains computational evidence.
The structural result above is independent of that claim.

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
