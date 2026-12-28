import ResidualOutputs
import Relabel

/-! Concrete upper bounds and their transport to all row and column permutations. -/
namespace ResidualWitnesses

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open ReadOnceTables

def circuit274960 : Circuit := ⟨[⟨.and, [4,7]⟩, ⟨.or, [1,3]⟩, ⟨.and, [5,10]⟩, ⟨.or, [2,3]⟩, ⟨.and, [6,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩], 15⟩

theorem upper274960 : RepSizeAtMost (table 274960) 13 :=
  ⟨circuit274960, by simp [Monotone2, circuit274960], by decide, by decide +kernel⟩

def circuit340496 : Circuit := ⟨[⟨.and, [4,7]⟩, ⟨.or, [2,3]⟩, ⟨.and, [6,10]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,12]⟩, ⟨.and, [5,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩], 16⟩

theorem upper340496 : RepSizeAtMost (table 340496) 13 :=
  ⟨circuit340496, by simp [Monotone2, circuit340496], by decide, by decide +kernel⟩

def circuit344864 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [5,9]⟩, ⟨.or, [2,7]⟩, ⟨.or, [1,11]⟩, ⟨.or, [4,6]⟩, ⟨.or, [3,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [10,15]⟩], 16⟩

theorem upper344864 : RepSizeAtMost (table 344864) 13 :=
  ⟨circuit344864, by simp [Monotone2, circuit344864], by decide, by decide +kernel⟩

def circuit344865 : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.and, [6,9]⟩, ⟨.or, [3,4]⟩, ⟨.and, [7,11]⟩, ⟨.or, [2,4]⟩, ⟨.or, [0,13]⟩, ⟨.and, [5,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩], 17⟩

theorem upper344865 : RepSizeAtMost (table 344865) 13 :=
  ⟨circuit344865, by simp [Monotone2, circuit344865], by decide, by decide +kernel⟩

def circuit414480 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [6,9]⟩, ⟨.or, [3,4]⟩, ⟨.and, [7,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [1,13]⟩, ⟨.and, [5,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩], 17⟩

theorem upper414480 : RepSizeAtMost (table 414480) 13 :=
  ⟨circuit414480, by simp [Monotone2, circuit414480], by decide, by decide +kernel⟩

def circuit414497 : Circuit := ⟨[⟨.or, [3,4]⟩, ⟨.and, [7,9]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,11]⟩, ⟨.and, [5,12]⟩, ⟨.or, [2,4]⟩, ⟨.or, [1,14]⟩, ⟨.and, [6,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩], 18⟩

theorem upper414497 : RepSizeAtMost (table 414497) 13 :=
  ⟨circuit414497, by simp [Monotone2, circuit414497], by decide, by decide +kernel⟩

def circuit471568 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [2,6]⟩, ⟨.or, [3,4]⟩, ⟨.and, [4,7]⟩, ⟨.or, [6,12]⟩, ⟨.or, [5,13]⟩, ⟨.and, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper471568 : RepSizeAtMost (table 471568) 13 :=
  ⟨circuit471568, by simp [Monotone2, circuit471568], by decide, by decide +kernel⟩

def circuit475664 : Circuit := ⟨[⟨.or, [1,4]⟩, ⟨.and, [5,9]⟩, ⟨.or, [2,4]⟩, ⟨.and, [6,11]⟩, ⟨.or, [3,4]⟩, ⟨.and, [7,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩], 16⟩

theorem upper475664 : RepSizeAtMost (table 475664) 13 :=
  ⟨circuit475664, by simp [Monotone2, circuit475664], by decide, by decide +kernel⟩

def circuit475920 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [3,4]⟩, ⟨.and, [7,10]⟩, ⟨.or, [2,4]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩], 16⟩

theorem upper475920 : RepSizeAtMost (table 475920) 13 :=
  ⟨circuit475920, by simp [Monotone2, circuit475920], by decide, by decide +kernel⟩

def circuit480016 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [2,4]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper480016 : RepSizeAtMost (table 480016) 13 :=
  ⟨circuit480016, by simp [Monotone2, circuit480016], by decide, by decide +kernel⟩

def circuit480032 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [2,4]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper480032 : RepSizeAtMost (table 480032) 13 :=
  ⟨circuit480032, by simp [Monotone2, circuit480032], by decide, by decide +kernel⟩

def circuit480033 : Circuit := ⟨[⟨.or, [0,2]⟩, ⟨.and, [5,9]⟩, ⟨.or, [2,4]⟩, ⟨.or, [1,11]⟩, ⟨.and, [6,12]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩], 18⟩

theorem upper480033 : RepSizeAtMost (table 480033) 13 :=
  ⟨circuit480033, by simp [Monotone2, circuit480033], by decide, by decide +kernel⟩

def circuit484656 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.and, [1,9]⟩, ⟨.or, [2,4]⟩, ⟨.or, [5,7]⟩, ⟨.and, [11,12]⟩, ⟨.or, [3,4]⟩, ⟨.or, [6,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩], 18⟩

theorem upper484656 : RepSizeAtMost (table 484656) 13 :=
  ⟨circuit484656, by simp [Monotone2, circuit484656], by decide, by decide +kernel⟩

def circuit484657 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.or, [5,6]⟩, ⟨.and, [1,10]⟩, ⟨.or, [2,4]⟩, ⟨.or, [5,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [3,4]⟩, ⟨.or, [6,7]⟩, ⟨.and, [15,16]⟩, ⟨.or, [14,17]⟩, ⟨.or, [11,18]⟩, ⟨.or, [9,19]⟩], 20⟩

theorem upper484657 : RepSizeAtMost (table 484657) 13 :=
  ⟨circuit484657, by simp [Monotone2, circuit484657], by decide, by decide +kernel⟩

def circuit541456 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [3,7]⟩, ⟨.or, [2,8]⟩, ⟨.or, [5,6]⟩, ⟨.or, [4,12]⟩, ⟨.and, [11,13]⟩, ⟨.or, [10,14]⟩, ⟨.or, [9,15]⟩], 16⟩

theorem upper541456 : RepSizeAtMost (table 541456) 13 :=
  ⟨circuit541456, by simp [Monotone2, circuit541456], by decide, by decide +kernel⟩

def circuit545552 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [4,8]⟩, ⟨.or, [5,6]⟩, ⟨.and, [2,11]⟩, ⟨.or, [5,7]⟩, ⟨.and, [3,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper545552 : RepSizeAtMost (table 545552) 13 :=
  ⟨circuit545552, by simp [Monotone2, circuit545552], by decide, by decide +kernel⟩

def circuit545569 : Circuit := ⟨[⟨.and, [3,7]⟩, ⟨.and, [4,8]⟩, ⟨.or, [1,2]⟩, ⟨.and, [6,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,13]⟩, ⟨.and, [5,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper545569 : RepSizeAtMost (table 545569) 13 :=
  ⟨circuit545569, by simp [Monotone2, circuit545569], by decide, by decide +kernel⟩

def circuit553488 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [2,6]⟩, ⟨.or, [3,8]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,12]⟩, ⟨.or, [4,13]⟩, ⟨.and, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper553488 : RepSizeAtMost (table 553488) 13 :=
  ⟨circuit553488, by simp [Monotone2, circuit553488], by decide, by decide +kernel⟩

def circuit553744 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [3,7]⟩, ⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper553744 : RepSizeAtMost (table 553744) 13 :=
  ⟨circuit553744, by simp [Monotone2, circuit553744], by decide, by decide +kernel⟩

def circuit553761 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [1,6]⟩, ⟨.and, [3,7]⟩, ⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [11,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper553761 : RepSizeAtMost (table 553761) 13 :=
  ⟨circuit553761, by simp [Monotone2, circuit553761], by decide, by decide +kernel⟩

def circuit554033 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,11]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper554033 : RepSizeAtMost (table 554033) 13 :=
  ⟨circuit554033, by simp [Monotone2, circuit554033], by decide, by decide +kernel⟩

def circuit554288 : Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper554288 : RepSizeAtMost (table 554288) 13 :=
  ⟨circuit554288, by simp [Monotone2, circuit554288], by decide, by decide +kernel⟩

def circuit611088 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [5,6]⟩, ⟨.and, [2,10]⟩, ⟨.or, [5,7]⟩, ⟨.and, [3,12]⟩, ⟨.or, [5,8]⟩, ⟨.and, [4,14]⟩, ⟨.or, [13,15]⟩, ⟨.or, [11,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper611088 : RepSizeAtMost (table 611088) 13 :=
  ⟨circuit611088, by simp [Monotone2, circuit611088], by decide, by decide +kernel⟩

def circuit611105 : Circuit := ⟨[⟨.and, [3,7]⟩, ⟨.and, [4,8]⟩, ⟨.or, [1,2]⟩, ⟨.and, [6,11]⟩, ⟨.or, [3,4]⟩, ⟨.or, [2,13]⟩, ⟨.or, [0,14]⟩, ⟨.and, [5,15]⟩, ⟨.or, [12,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper611105 : RepSizeAtMost (table 611105) 13 :=
  ⟨circuit611105, by simp [Monotone2, circuit611105], by decide, by decide +kernel⟩

def circuit614928 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [2,6]⟩, ⟨.or, [5,8]⟩, ⟨.or, [3,11]⟩, ⟨.or, [6,7]⟩, ⟨.or, [4,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩], 17⟩

theorem upper614928 : RepSizeAtMost (table 614928) 13 :=
  ⟨circuit614928, by simp [Monotone2, circuit614928], by decide, by decide +kernel⟩

def circuit619024 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.or, [3,9]⟩, ⟨.or, [2,10]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [6,14]⟩, ⟨.or, [4,15]⟩, ⟨.and, [11,16]⟩], 17⟩

theorem upper619024 : RepSizeAtMost (table 619024) 13 :=
  ⟨circuit619024, by simp [Monotone2, circuit619024], by decide, by decide +kernel⟩

def circuit619280 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [3,7]⟩, ⟨.or, [5,8]⟩, ⟨.and, [4,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper619280 : RepSizeAtMost (table 619280) 13 :=
  ⟨circuit619280, by simp [Monotone2, circuit619280], by decide, by decide +kernel⟩

def circuit619297 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [1,6]⟩, ⟨.and, [3,7]⟩, ⟨.or, [5,8]⟩, ⟨.and, [4,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [10,18]⟩, ⟨.or, [9,19]⟩], 20⟩

theorem upper619297 : RepSizeAtMost (table 619297) 13 :=
  ⟨circuit619297, by simp [Monotone2, circuit619297], by decide, by decide +kernel⟩

def circuit619568 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,11]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩], 17⟩

theorem upper619568 : RepSizeAtMost (table 619568) 13 :=
  ⟨circuit619568, by simp [Monotone2, circuit619568], by decide, by decide +kernel⟩

def circuit619825 : Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.or, [1,3]⟩, ⟨.and, [6,10]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [5,15]⟩], 16⟩

theorem upper619825 : RepSizeAtMost (table 619825) 13 :=
  ⟨circuit619825, by simp [Monotone2, circuit619825], by decide, by decide +kernel⟩

def circuit624416 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.and, [3,8]⟩, ⟨.or, [5,8]⟩, ⟨.and, [4,11]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,13]⟩, ⟨.and, [2,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper624416 : RepSizeAtMost (table 624416) 13 :=
  ⟨circuit624416, by simp [Monotone2, circuit624416], by decide, by decide +kernel⟩

def circuit624417 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [6,7]⟩, ⟨.and, [2,10]⟩, ⟨.or, [3,4]⟩, ⟨.and, [8,12]⟩, ⟨.or, [2,4]⟩, ⟨.or, [0,14]⟩, ⟨.and, [5,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper624417 : RepSizeAtMost (table 624417) 13 :=
  ⟨circuit624417, by simp [Monotone2, circuit624417], by decide, by decide +kernel⟩

def circuit624433 : Circuit := ⟨[⟨.and, [2,7]⟩, ⟨.or, [0,4]⟩, ⟨.and, [5,10]⟩, ⟨.or, [2,8]⟩, ⟨.or, [1,12]⟩, ⟨.or, [5,6]⟩, ⟨.or, [4,14]⟩, ⟨.or, [3,15]⟩, ⟨.and, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper624433 : RepSizeAtMost (table 624433) 13 :=
  ⟨circuit624433, by simp [Monotone2, circuit624433], by decide, by decide +kernel⟩

def circuit694032 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [5,8]⟩, ⟨.and, [3,10]⟩, ⟨.or, [6,8]⟩, ⟨.and, [4,12]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,14]⟩, ⟨.and, [2,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper694032 : RepSizeAtMost (table 694032) 13 :=
  ⟨circuit694032, by simp [Monotone2, circuit694032], by decide, by decide +kernel⟩

def circuit694384 : Circuit := ⟨[⟨.and, [1,7]⟩, ⟨.or, [1,3]⟩, ⟨.and, [5,10]⟩, ⟨.or, [1,4]⟩, ⟨.and, [6,12]⟩, ⟨.or, [3,4]⟩, ⟨.or, [2,14]⟩, ⟨.and, [8,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper694384 : RepSizeAtMost (table 694384) 13 :=
  ⟨circuit694384, by simp [Monotone2, circuit694384], by decide, by decide +kernel⟩

def circuit694385 : Circuit := ⟨[⟨.and, [1,7]⟩, ⟨.or, [1,4]⟩, ⟨.and, [6,10]⟩, ⟨.or, [1,3]⟩, ⟨.or, [0,12]⟩, ⟨.and, [5,13]⟩, ⟨.or, [3,4]⟩, ⟨.or, [2,15]⟩, ⟨.and, [8,16]⟩, ⟨.or, [14,17]⟩, ⟨.or, [11,18]⟩, ⟨.or, [9,19]⟩], 20⟩

theorem upper694385 : RepSizeAtMost (table 694385) 13 :=
  ⟨circuit694385, by simp [Monotone2, circuit694385], by decide, by decide +kernel⟩

def circuit750352 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [3,7]⟩, ⟨.and, [4,8]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,4]⟩, ⟨.or, [2,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [11,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper750352 : RepSizeAtMost (table 750352) 13 :=
  ⟨circuit750352, by simp [Monotone2, circuit750352], by decide, by decide +kernel⟩

def circuit750641 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,11]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,14]⟩, ⟨.and, [13,15]⟩, ⟨.or, [12,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper750641 : RepSizeAtMost (table 750641) 13 :=
  ⟨circuit750641, by simp [Monotone2, circuit750641], by decide, by decide +kernel⟩

def circuit750864 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [3,6]⟩, ⟨.or, [6,8]⟩, ⟨.or, [5,11]⟩, ⟨.and, [4,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper750864 : RepSizeAtMost (table 750864) 13 :=
  ⟨circuit750864, by simp [Monotone2, circuit750864], by decide, by decide +kernel⟩

def circuit750880 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,11]⟩, ⟨.and, [6,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩], 18⟩

theorem upper750880 : RepSizeAtMost (table 750880) 13 :=
  ⟨circuit750880, by simp [Monotone2, circuit750880], by decide, by decide +kernel⟩

def circuit750896 : Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [10,11]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,14]⟩, ⟨.and, [13,15]⟩, ⟨.or, [12,16]⟩, ⟨.or, [9,17]⟩], 18⟩

theorem upper750896 : RepSizeAtMost (table 750896) 13 :=
  ⟨circuit750896, by simp [Monotone2, circuit750896], by decide, by decide +kernel⟩

def circuit750897 : Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,10]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,12]⟩, ⟨.and, [6,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [5,16]⟩], 17⟩

theorem upper750897 : RepSizeAtMost (table 750897) 13 :=
  ⟨circuit750897, by simp [Monotone2, circuit750897], by decide, by decide +kernel⟩

def circuit750898 : Circuit := ⟨[⟨.and, [0,6]⟩, ⟨.and, [4,8]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [11,12]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,4]⟩, ⟨.or, [1,15]⟩, ⟨.and, [14,16]⟩, ⟨.or, [13,17]⟩, ⟨.or, [10,18]⟩, ⟨.or, [9,19]⟩], 20⟩

theorem upper750898 : RepSizeAtMost (table 750898) 13 :=
  ⟨circuit750898, by simp [Monotone2, circuit750898], by decide, by decide +kernel⟩

def circuit750912 : Circuit := ⟨[⟨.and, [1,7]⟩, ⟨.and, [3,6]⟩, ⟨.or, [6,8]⟩, ⟨.or, [5,11]⟩, ⟨.and, [4,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩], 19⟩

theorem upper750912 : RepSizeAtMost (table 750912) 13 :=
  ⟨circuit750912, by simp [Monotone2, circuit750912], by decide, by decide +kernel⟩

def circuit750913 : Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.or, [0,2]⟩, ⟨.and, [5,10]⟩, ⟨.or, [2,3]⟩, ⟨.or, [1,12]⟩, ⟨.and, [7,13]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,6]⟩, ⟨.and, [15,16]⟩, ⟨.or, [14,17]⟩, ⟨.or, [11,18]⟩, ⟨.or, [9,19]⟩], 20⟩

theorem upper750913 : RepSizeAtMost (table 750913) 13 :=
  ⟨circuit750913, by simp [Monotone2, circuit750913], by decide, by decide +kernel⟩

def circuit755539 : Circuit := ⟨[⟨.or, [3,4]⟩, ⟨.and, [8,9]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [11,12]⟩, ⟨.or, [5,6]⟩, ⟨.or, [2,4]⟩, ⟨.or, [0,15]⟩, ⟨.and, [14,16]⟩, ⟨.or, [13,17]⟩, ⟨.or, [10,18]⟩], 19⟩

theorem upper755539 : RepSizeAtMost (table 755539) 13 :=
  ⟨circuit755539, by simp [Monotone2, circuit755539], by decide, by decide +kernel⟩

def circuit759635 : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.and, [7,9]⟩, ⟨.or, [3,4]⟩, ⟨.and, [8,11]⟩, ⟨.or, [2,4]⟩, ⟨.or, [0,13]⟩, ⟨.and, [6,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [5,17]⟩], 18⟩

theorem upper759635 : RepSizeAtMost (table 759635) 13 :=
  ⟨circuit759635, by simp [Monotone2, circuit759635], by decide, by decide +kernel⟩

def circuit898864 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [7,9]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,8]⟩, ⟨.and, [11,12]⟩, ⟨.or, [5,6]⟩, ⟨.or, [2,3]⟩, ⟨.or, [1,15]⟩, ⟨.and, [14,16]⟩, ⟨.or, [13,17]⟩, ⟨.or, [10,18]⟩], 19⟩

theorem upper898864 : RepSizeAtMost (table 898864) 13 :=
  ⟨circuit898864, by simp [Monotone2, circuit898864], by decide, by decide +kernel⟩

def circuit898865 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [7,9]⟩, ⟨.or, [3,4]⟩, ⟨.and, [8,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [1,13]⟩, ⟨.and, [6,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [5,17]⟩], 18⟩

theorem upper898865 : RepSizeAtMost (table 898865) 13 :=
  ⟨circuit898865, by simp [Monotone2, circuit898865], by decide, by decide +kernel⟩

def circuit898899 : Circuit := ⟨[⟨.or, [3,4]⟩, ⟨.and, [8,9]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,11]⟩, ⟨.and, [6,12]⟩, ⟨.or, [2,4]⟩, ⟨.or, [1,14]⟩, ⟨.and, [7,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [5,18]⟩], 19⟩

theorem upper898899 : RepSizeAtMost (table 898899) 13 :=
  ⟨circuit898899, by simp [Monotone2, circuit898899], by decide, by decide +kernel⟩

def circuit898912 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [2,4]⟩, ⟨.or, [1,10]⟩, ⟨.and, [7,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,8]⟩, ⟨.and, [16,17]⟩, ⟨.or, [15,18]⟩, ⟨.or, [12,19]⟩, ⟨.or, [9,20]⟩], 21⟩

theorem upper898912 : RepSizeAtMost (table 898912) 13 :=
  ⟨circuit898912, by simp [Monotone2, circuit898912], by decide, by decide +kernel⟩

def circuit898914 : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.and, [2,5]⟩, ⟨.or, [4,9]⟩, ⟨.and, [7,11]⟩, ⟨.or, [3,9]⟩, ⟨.or, [0,13]⟩, ⟨.and, [6,14]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,8]⟩, ⟨.and, [16,17]⟩, ⟨.or, [15,18]⟩, ⟨.or, [12,19]⟩, ⟨.or, [10,20]⟩], 21⟩

theorem upper898914 : RepSizeAtMost (table 898914) 13 :=
  ⟨circuit898914, by simp [Monotone2, circuit898914], by decide, by decide +kernel⟩

def circuit999952 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.and, [2,6]⟩, ⟨.and, [3,7]⟩, ⟨.or, [10,11]⟩, ⟨.or, [9,12]⟩, ⟨.or, [4,13]⟩], 14⟩

theorem upper999952 : RepSizeAtMost (table 999952) 13 :=
  ⟨circuit999952, by simp [Monotone2, circuit999952], by decide, by decide +kernel⟩

def circuit1000208 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [2,7]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,11]⟩, ⟨.and, [10,12]⟩, ⟨.or, [9,13]⟩, ⟨.or, [4,14]⟩], 15⟩

theorem upper1000208 : RepSizeAtMost (table 1000208) 13 :=
  ⟨circuit1000208, by simp [Monotone2, circuit1000208], by decide, by decide +kernel⟩

def circuit1000225 : Circuit := ⟨[⟨.and, [3,7]⟩, ⟨.or, [0,2]⟩, ⟨.and, [5,10]⟩, ⟨.or, [1,2]⟩, ⟨.and, [6,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1000225 : RepSizeAtMost (table 1000225) 13 :=
  ⟨circuit1000225, by simp [Monotone2, circuit1000225], by decide, by decide +kernel⟩

def circuit1004304 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [5,6]⟩, ⟨.and, [2,10]⟩, ⟨.or, [5,7]⟩, ⟨.and, [3,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1004304 : RepSizeAtMost (table 1004304) 13 :=
  ⟨circuit1004304, by simp [Monotone2, circuit1004304], by decide, by decide +kernel⟩

def circuit1004320 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [5,6]⟩, ⟨.and, [2,10]⟩, ⟨.or, [5,7]⟩, ⟨.and, [3,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1004320 : RepSizeAtMost (table 1004320) 13 :=
  ⟨circuit1004320, by simp [Monotone2, circuit1004320], by decide, by decide +kernel⟩

def circuit1004321 : Circuit := ⟨[⟨.and, [3,7]⟩, ⟨.or, [1,2]⟩, ⟨.and, [6,10]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,12]⟩, ⟨.and, [5,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1004321 : RepSizeAtMost (table 1004321) 13 :=
  ⟨circuit1004321, by simp [Monotone2, circuit1004321], by decide, by decide +kernel⟩

def circuit1004594 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.and, [5,9]⟩, ⟨.or, [1,7]⟩, ⟨.or, [0,11]⟩, ⟨.or, [3,6]⟩, ⟨.or, [2,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1004594 : RepSizeAtMost (table 1004594) 13 :=
  ⟨circuit1004594, by simp [Monotone2, circuit1004594], by decide, by decide +kernel⟩

def circuit1008944 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.and, [1,9]⟩, ⟨.or, [5,7]⟩, ⟨.and, [2,11]⟩, ⟨.or, [6,7]⟩, ⟨.and, [3,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1008944 : RepSizeAtMost (table 1008944) 13 :=
  ⟨circuit1008944, by simp [Monotone2, circuit1008944], by decide, by decide +kernel⟩

def circuit1008945 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.and, [6,9]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,11]⟩, ⟨.or, [1,2]⟩, ⟨.or, [0,13]⟩, ⟨.and, [5,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1008945 : RepSizeAtMost (table 1008945) 13 :=
  ⟨circuit1008945, by simp [Monotone2, circuit1008945], by decide, by decide +kernel⟩

def circuit1012240 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [3,11]⟩, ⟨.or, [6,12]⟩, ⟨.and, [10,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1012240 : RepSizeAtMost (table 1012240) 13 :=
  ⟨circuit1012240, by simp [Monotone2, circuit1012240], by decide, by decide +kernel⟩

def circuit1012496 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [2,3]⟩, ⟨.and, [3,7]⟩, ⟨.or, [6,11]⟩, ⟨.or, [5,12]⟩, ⟨.and, [10,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1012496 : RepSizeAtMost (table 1012496) 13 :=
  ⟨circuit1012496, by simp [Monotone2, circuit1012496], by decide, by decide +kernel⟩

def circuit1012513 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [1,6]⟩, ⟨.or, [2,3]⟩, ⟨.and, [3,7]⟩, ⟨.or, [6,12]⟩, ⟨.or, [5,13]⟩, ⟨.and, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1012513 : RepSizeAtMost (table 1012513) 13 :=
  ⟨circuit1012513, by simp [Monotone2, circuit1012513], by decide, by decide +kernel⟩

def circuit1012785 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,10]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1012785 : RepSizeAtMost (table 1012785) 13 :=
  ⟨circuit1012785, by simp [Monotone2, circuit1012785], by decide, by decide +kernel⟩

def circuit1013040 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [9,10]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1013040 : RepSizeAtMost (table 1013040) 13 :=
  ⟨circuit1013040, by simp [Monotone2, circuit1013040], by decide, by decide +kernel⟩

def circuit1013041 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.and, [6,9]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,11]⟩, ⟨.or, [10,12]⟩, ⟨.or, [5,13]⟩, ⟨.or, [4,14]⟩], 15⟩

theorem upper1013041 : RepSizeAtMost (table 1013041) 13 :=
  ⟨circuit1013041, by simp [Monotone2, circuit1013041], by decide, by decide +kernel⟩

def circuit1013042 : Circuit := ⟨[⟨.and, [0,6]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1013042 : RepSizeAtMost (table 1013042) 13 :=
  ⟨circuit1013042, by simp [Monotone2, circuit1013042], by decide, by decide +kernel⟩

def circuit1013331 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.and, [0,9]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [11,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [6,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [4,18]⟩], 19⟩

theorem upper1013331 : RepSizeAtMost (table 1013331) 13 :=
  ⟨circuit1013331, by simp [Monotone2, circuit1013331], by decide, by decide +kernel⟩

def circuit1016881 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [2,7]⟩, ⟨.or, [1,8]⟩, ⟨.or, [5,6]⟩, ⟨.or, [3,12]⟩, ⟨.and, [11,13]⟩, ⟨.or, [10,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1016881 : RepSizeAtMost (table 1016881) 13 :=
  ⟨circuit1016881, by simp [Monotone2, circuit1016881], by decide, by decide +kernel⟩

def circuit1017136 : Circuit := ⟨[⟨.and, [3,8]⟩, ⟨.or, [5,6]⟩, ⟨.and, [1,10]⟩, ⟨.or, [5,7]⟩, ⟨.and, [2,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1017136 : RepSizeAtMost (table 1017136) 13 :=
  ⟨circuit1017136, by simp [Monotone2, circuit1017136], by decide, by decide +kernel⟩

def circuit1017137 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [3,8]⟩, ⟨.or, [5,6]⟩, ⟨.and, [1,11]⟩, ⟨.or, [5,7]⟩, ⟨.and, [2,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1017137 : RepSizeAtMost (table 1017137) 13 :=
  ⟨circuit1017137, by simp [Monotone2, circuit1017137], by decide, by decide +kernel⟩

def circuit1017633 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [1,6]⟩, ⟨.or, [2,8]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,12]⟩, ⟨.or, [3,13]⟩, ⟨.and, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1017633 : RepSizeAtMost (table 1017633) 13 :=
  ⟨circuit1017633, by simp [Monotone2, circuit1017633], by decide, by decide +kernel⟩

def circuit1017649 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.and, [2,7]⟩, ⟨.and, [3,8]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1017649 : RepSizeAtMost (table 1017649) 13 :=
  ⟨circuit1017649, by simp [Monotone2, circuit1017649], by decide, by decide +kernel⟩

def circuit1017683 : Circuit := ⟨[⟨.and, [3,8]⟩, ⟨.or, [0,2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1017683 : RepSizeAtMost (table 1017683) 13 :=
  ⟨circuit1017683, by simp [Monotone2, circuit1017683], by decide, by decide +kernel⟩

def circuit1021232 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.and, [1,9]⟩, ⟨.or, [5,7]⟩, ⟨.and, [2,11]⟩, ⟨.or, [5,8]⟩, ⟨.and, [3,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1021232 : RepSizeAtMost (table 1021232) 13 :=
  ⟨circuit1021232, by simp [Monotone2, circuit1021232], by decide, by decide +kernel⟩

def circuit1021233 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.and, [2,7]⟩, ⟨.and, [3,8]⟩, ⟨.or, [10,11]⟩, ⟨.or, [9,12]⟩, ⟨.or, [5,13]⟩, ⟨.or, [4,14]⟩], 15⟩

theorem upper1021233 : RepSizeAtMost (table 1021233) 13 :=
  ⟨circuit1021233, by simp [Monotone2, circuit1021233], by decide, by decide +kernel⟩

def circuit1021488 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.and, [1,9]⟩, ⟨.or, [5,8]⟩, ⟨.or, [2,11]⟩, ⟨.or, [6,7]⟩, ⟨.or, [3,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1021488 : RepSizeAtMost (table 1021488) 13 :=
  ⟨circuit1021488, by simp [Monotone2, circuit1021488], by decide, by decide +kernel⟩

def circuit1021728 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [5,8]⟩, ⟨.and, [3,10]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,12]⟩, ⟨.and, [2,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1021728 : RepSizeAtMost (table 1021728) 13 :=
  ⟨circuit1021728, by simp [Monotone2, circuit1021728], by decide, by decide +kernel⟩

def circuit1021729 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.or, [2,9]⟩, ⟨.or, [1,10]⟩, ⟨.or, [0,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [6,14]⟩, ⟨.or, [3,15]⟩, ⟨.and, [11,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1021729 : RepSizeAtMost (table 1021729) 13 :=
  ⟨circuit1021729, by simp [Monotone2, circuit1021729], by decide, by decide +kernel⟩

def circuit1021744 : Circuit := ⟨[⟨.and, [2,7]⟩, ⟨.or, [5,8]⟩, ⟨.and, [3,10]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1021744 : RepSizeAtMost (table 1021744) 13 :=
  ⟨circuit1021744, by simp [Monotone2, circuit1021744], by decide, by decide +kernel⟩

def circuit1021745 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [2,8]⟩, ⟨.or, [6,7]⟩, ⟨.or, [3,11]⟩, ⟨.and, [10,12]⟩, ⟨.or, [9,13]⟩, ⟨.or, [5,14]⟩, ⟨.or, [4,15]⟩], 16⟩

theorem upper1021745 : RepSizeAtMost (table 1021745) 13 :=
  ⟨circuit1021745, by simp [Monotone2, circuit1021745], by decide, by decide +kernel⟩

def circuit1021763 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.and, [3,9]⟩, ⟨.or, [1,2]⟩, ⟨.and, [7,11]⟩, ⟨.or, [0,2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1021763 : RepSizeAtMost (table 1021763) 13 :=
  ⟨circuit1021763, by simp [Monotone2, circuit1021763], by decide, by decide +kernel⟩

def circuit1021779 : Circuit := ⟨[⟨.and, [3,8]⟩, ⟨.or, [0,2]⟩, ⟨.and, [6,10]⟩, ⟨.or, [1,2]⟩, ⟨.and, [7,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [5,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1021779 : RepSizeAtMost (table 1021779) 13 :=
  ⟨circuit1021779, by simp [Monotone2, circuit1021779], by decide, by decide +kernel⟩

def circuit1026416 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.and, [2,9]⟩, ⟨.or, [6,8]⟩, ⟨.and, [3,11]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,13]⟩, ⟨.and, [1,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1026416 : RepSizeAtMost (table 1026416) 13 :=
  ⟨circuit1026416, by simp [Monotone2, circuit1026416], by decide, by decide +kernel⟩

def circuit1026417 : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.or, [5,8]⟩, ⟨.and, [2,10]⟩, ⟨.or, [6,8]⟩, ⟨.and, [3,12]⟩, ⟨.or, [6,7]⟩, ⟨.or, [5,14]⟩, ⟨.and, [1,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩, ⟨.or, [4,19]⟩], 20⟩

theorem upper1026417 : RepSizeAtMost (table 1026417) 13 :=
  ⟨circuit1026417, by simp [Monotone2, circuit1026417], by decide, by decide +kernel⟩

def circuit1026439 : Circuit := ⟨[⟨.and, [0,7]⟩, ⟨.or, [0,2]⟩, ⟨.and, [5,10]⟩, ⟨.or, [0,3]⟩, ⟨.and, [6,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [1,14]⟩, ⟨.and, [8,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [11,17]⟩, ⟨.or, [9,18]⟩, ⟨.or, [4,19]⟩], 20⟩

theorem upper1026439 : RepSizeAtMost (table 1026439) 13 :=
  ⟨circuit1026439, by simp [Monotone2, circuit1026439], by decide, by decide +kernel⟩

def circuit1029904 : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [2,3]⟩, ⟨.and, [2,7]⟩, ⟨.and, [3,8]⟩, ⟨.or, [11,12]⟩, ⟨.or, [6,13]⟩, ⟨.or, [5,14]⟩, ⟨.and, [10,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1029904 : RepSizeAtMost (table 1029904) 13 :=
  ⟨circuit1029904, by simp [Monotone2, circuit1029904], by decide, by decide +kernel⟩

def circuit1029937 : Circuit := ⟨[⟨.and, [1,6]⟩, ⟨.or, [6,7]⟩, ⟨.and, [2,10]⟩, ⟨.or, [6,8]⟩, ⟨.and, [3,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [5,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1029937 : RepSizeAtMost (table 1029937) 13 :=
  ⟨circuit1029937, by simp [Monotone2, circuit1029937], by decide, by decide +kernel⟩

def circuit1029968 : Circuit := ⟨[⟨.and, [2,6]⟩, ⟨.or, [6,8]⟩, ⟨.or, [5,10]⟩, ⟨.and, [3,11]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [13,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [9,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1029968 : RepSizeAtMost (table 1029968) 13 :=
  ⟨circuit1029968, by simp [Monotone2, circuit1029968], by decide, by decide +kernel⟩

def circuit1029969 : Circuit := ⟨[⟨.and, [1,7]⟩, ⟨.or, [6,7]⟩, ⟨.and, [2,10]⟩, ⟨.or, [6,8]⟩, ⟨.and, [3,12]⟩, ⟨.or, [11,13]⟩, ⟨.or, [9,14]⟩, ⟨.or, [5,15]⟩, ⟨.or, [4,16]⟩], 17⟩

theorem upper1029969 : RepSizeAtMost (table 1029969) 13 :=
  ⟨circuit1029969, by simp [Monotone2, circuit1029969], by decide, by decide +kernel⟩

def circuit1029970 : Circuit := ⟨[⟨.or, [5,8]⟩, ⟨.and, [3,9]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,11]⟩, ⟨.and, [6,12]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [4,18]⟩], 19⟩

theorem upper1029970 : RepSizeAtMost (table 1029970) 13 :=
  ⟨circuit1029970, by simp [Monotone2, circuit1029970], by decide, by decide +kernel⟩

def circuit1029971 : Circuit := ⟨[⟨.and, [3,8]⟩, ⟨.or, [1,2]⟩, ⟨.and, [7,10]⟩, ⟨.or, [2,3]⟩, ⟨.or, [0,12]⟩, ⟨.and, [6,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [5,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1029971 : RepSizeAtMost (table 1029971) 13 :=
  ⟨circuit1029971, by simp [Monotone2, circuit1029971], by decide, by decide +kernel⟩

def circuit1029972 : Circuit := ⟨[⟨.and, [0,7]⟩, ⟨.and, [2,6]⟩, ⟨.or, [6,8]⟩, ⟨.or, [5,11]⟩, ⟨.and, [3,12]⟩, ⟨.or, [1,2]⟩, ⟨.or, [5,7]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [9,18]⟩, ⟨.or, [4,19]⟩], 20⟩

theorem upper1029972 : RepSizeAtMost (table 1029972) 13 :=
  ⟨circuit1029972, by simp [Monotone2, circuit1029972], by decide, by decide +kernel⟩

def circuit1030517 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.and, [6,9]⟩, ⟨.or, [1,8]⟩, ⟨.or, [0,11]⟩, ⟨.or, [3,7]⟩, ⟨.or, [2,13]⟩, ⟨.and, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [5,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1030517 : RepSizeAtMost (table 1030517) 13 :=
  ⟨circuit1030517, by simp [Monotone2, circuit1030517], by decide, by decide +kernel⟩

def circuit1039216 : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.and, [6,9]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [11,12]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,8]⟩, ⟨.and, [14,15]⟩, ⟨.or, [13,16]⟩, ⟨.or, [10,17]⟩, ⟨.or, [4,18]⟩], 19⟩

theorem upper1039216 : RepSizeAtMost (table 1039216) 13 :=
  ⟨circuit1039216, by simp [Monotone2, circuit1039216], by decide, by decide +kernel⟩

def circuit1039217 : Circuit := ⟨[⟨.or, [6,7]⟩, ⟨.and, [1,9]⟩, ⟨.or, [6,8]⟩, ⟨.and, [2,11]⟩, ⟨.or, [7,8]⟩, ⟨.and, [3,13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [5,16]⟩, ⟨.or, [4,17]⟩], 18⟩

theorem upper1039217 : RepSizeAtMost (table 1039217) 13 :=
  ⟨circuit1039217, by simp [Monotone2, circuit1039217], by decide, by decide +kernel⟩

def circuit1039218 : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.or, [0,9]⟩, ⟨.and, [6,10]⟩, ⟨.or, [1,3]⟩, ⟨.or, [5,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,8]⟩, ⟨.and, [15,16]⟩, ⟨.or, [14,17]⟩, ⟨.or, [11,18]⟩, ⟨.or, [4,19]⟩], 20⟩

theorem upper1039218 : RepSizeAtMost (table 1039218) 13 :=
  ⟨circuit1039218, by simp [Monotone2, circuit1039218], by decide, by decide +kernel⟩

def circuit1039219 : Circuit := ⟨[⟨.or, [1,3]⟩, ⟨.and, [7,9]⟩, ⟨.or, [2,3]⟩, ⟨.and, [8,11]⟩, ⟨.or, [1,2]⟩, ⟨.or, [0,13]⟩, ⟨.and, [6,14]⟩, ⟨.or, [12,15]⟩, ⟨.or, [10,16]⟩, ⟨.or, [5,17]⟩, ⟨.or, [4,18]⟩], 19⟩

theorem upper1039219 : RepSizeAtMost (table 1039219) 13 :=
  ⟨circuit1039219, by simp [Monotone2, circuit1039219], by decide, by decide +kernel⟩

def circuit1039222 : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.and, [1,5]⟩, ⟨.or, [2,9]⟩, ⟨.and, [6,11]⟩, ⟨.or, [3,9]⟩, ⟨.and, [7,13]⟩, ⟨.or, [2,3]⟩, ⟨.or, [5,8]⟩, ⟨.and, [15,16]⟩, ⟨.or, [14,17]⟩, ⟨.or, [12,18]⟩, ⟨.or, [10,19]⟩, ⟨.or, [4,20]⟩], 21⟩

theorem upper1039222 : RepSizeAtMost (table 1039222) 13 :=
  ⟨circuit1039222, by simp [Monotone2, circuit1039222], by decide, by decide +kernel⟩

def representatives : List Nat := [274960, 340496, 344864, 344865, 414480, 414497, 471568, 475664, 475920, 480016, 480032, 480033, 484656, 484657, 541456, 545552, 545569, 553488, 553744, 553761, 554033, 554288, 611088, 611105, 614928, 619024, 619280, 619297, 619568, 619825, 624416, 624417, 624433, 694032, 694384, 694385, 750352, 750641, 750864, 750880, 750896, 750897, 750898, 750912, 750913, 755539, 759635, 898864, 898865, 898899, 898912, 898914, 999952, 1000208, 1000225, 1004304, 1004320, 1004321, 1004594, 1008944, 1008945, 1012240, 1012496, 1012513, 1012785, 1013040, 1013041, 1013042, 1013331, 1016881, 1017136, 1017137, 1017633, 1017649, 1017683, 1021232, 1021233, 1021488, 1021728, 1021729, 1021744, 1021745, 1021763, 1021779, 1026416, 1026417, 1026439, 1029904, 1029937, 1029968, 1029969, 1029970, 1029971, 1029972, 1030517, 1039216, 1039217, 1039218, 1039219, 1039222]

set_option maxHeartbeats 1000000 in
theorem allRepresentatives : ∀ n ∈ representatives, RepSizeAtMost (table n) 13 := by
  unfold representatives
  refine List.forall_mem_cons.mpr ⟨upper274960, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper340496, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper344864, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper344865, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper414480, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper414497, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper471568, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper475664, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper475920, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper480016, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper480032, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper480033, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper484656, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper484657, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper541456, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper545552, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper545569, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper553488, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper553744, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper553761, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper554033, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper554288, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper611088, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper611105, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper614928, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper619024, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper619280, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper619297, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper619568, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper619825, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper624416, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper624417, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper624433, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper694032, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper694384, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper694385, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750352, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750641, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750864, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750880, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750896, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750897, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750898, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750912, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper750913, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper755539, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper759635, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper898864, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper898865, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper898899, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper898912, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper898914, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper999952, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1000208, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1000225, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1004304, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1004320, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1004321, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1004594, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1008944, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1008945, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1012240, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1012496, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1012513, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1012785, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1013040, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1013041, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1013042, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1013331, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1016881, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1017136, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1017137, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1017633, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1017649, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1017683, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021232, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021233, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021488, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021728, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021729, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021744, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021745, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021763, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1021779, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1026416, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1026417, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1026439, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029904, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029937, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029968, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029969, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029970, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029971, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1029972, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1030517, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1039216, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1039217, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1039218, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1039219, ?_⟩
  refine List.forall_mem_cons.mpr ⟨upper1039222, ?_⟩
  simp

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
