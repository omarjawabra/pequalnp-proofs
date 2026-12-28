"""Emit kernel-checkable monotone circuit witnesses for the enumerated representatives."""
from pathlib import Path
import json
import subprocess
import sys

root = Path(__file__).resolve().parent
targets = json.loads((root / 'tables.json').read_text())['union']['representatives']
data = subprocess.run([sys.argv[1]], input=' '.join(map(str, targets)), check=True,
                      text=True, capture_output=True).stdout.splitlines()
assert len(data) == len(targets)
data.sort(key=lambda line: int(line.split()[0]))
proofs = ['''import ResidualOutputs
import Relabel

/-! Concrete upper bounds and their transport to all row and column permutations. -/
namespace ResidualWitnesses

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open ReadOnceTables

''']
missing = []
sizes = {}
for z, line in zip(targets, data):
    zid, *tokens = line.split()
    assert int(zid) == z
    if not tokens:
        missing.append(z)
        continue
    assert len(tokens) % 3 == 0
    gates = []
    for i in range(0,len(tokens),3):
        op, a, b = tokens[i:i+3]
        assert 0 <= int(a) < 9+len(gates) and 0 <= int(b) < 9+len(gates)
        kind = {'&':'and','|':'or'}[op]
        gates.append(f'⟨.{kind}, [{a},{b}]⟩')
    assert len(gates) <= 13
    sizes[len(gates)] = sizes.get(len(gates),0) + 1
    proofs.append(f'''def circuit{z} : Circuit := ⟨[{", ".join(gates)}], {8+len(gates)}⟩

theorem upper{z} : RepSizeAtMost (table {z}) 13 :=
  ⟨circuit{z}, by simp [Monotone2, circuit{z}], by decide, by decide +kernel⟩

''')
print('Gate counts:', sorted(sizes.items()), 'Missing:', missing)
assert not missing
proofs.append(f'''def representatives : List Nat := {targets}

set_option maxHeartbeats 1000000 in
theorem allRepresentatives : ∀ n ∈ representatives, RepSizeAtMost (table n) 13 := by
  unfold representatives
''')
for z in targets:
    proofs.append(f'  refine List.forall_mem_cons.mpr ⟨upper{z}, ?_⟩\n')
proofs.append('''  simp

def covered (z : Nat) : Prop :=
  ∃ n ∈ representatives, ∃ (f : Fin 5 → Fin 5) (g : Fin 4 → Fin 4),
    Function.Surjective f ∧ Function.Surjective g ∧
    table z = (fun i j => table n (f i) (g j))

theorem upperOfCovered {z : Nat} (h : covered z) : RepSizeAtMost (table z) 13 := by
  obtain ⟨n,hn,f,g,hf,hg,eq⟩ := h
  rw [eq]
  exact (PEqualNP.Outside.L_meta_25464 5 4 5 4 13 0 (table n) f g hf hg).1 (allRepresentatives n hn)

theorem coverage (remaining : ∀ z ∈ ResidualOutputs.outputs, distinctTable (table z) → covered z) :
    ResidualProgramTables.ProgramCoverage :=
  ResidualOutputs.coverage fun z hz hd => upperOfCovered (remaining z hz hd)

#print axioms allRepresentatives
#print axioms upperOfCovered
#print axioms coverage

end ResidualWitnesses
''')
(root / 'ResidualWitnesses.lean').write_text(''.join(proofs))
