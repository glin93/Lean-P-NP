import Lean
import Lab
import Bonus
import Experiments

-- #print axioms 让人读。这里还要求每个列出的声明存在，并检查传递依赖。
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``BeyondDean.easy, ``BeyondDean.factor, ``BeyondDean.allSolutions,
    ``BeyondDean.criterion, ``BeyondDean.modSix, ``BeyondDean.failure,
    ``BeyondDean.integers, ``BeyondDean.viaCriterion, ``BeyondDean.solve,
    ``BeyondDean.solve_spec, ``flipTactic, ``flipTerm, ``steps, ``naive,
    ``BeyondDean.doubleList_spec, ``BeyondDean.solve_increasing,
    ``BeyondDean.solve_nodup, ``BeyondDean.solve_fin,
    ``BeyondDean.MatrixWitness.orderMatters, ``BeyondDean.zeroModulus,
    ``BeyondDean.zeroBlind, ``BeyondDean.positiveControl,
    ``BeyondDean.sixColumn, ``BeyondDean.zeroColumn]
  for decl in targets do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"Checked transitive axioms of {targets.length} declarations."
