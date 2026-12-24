import BealeCollatz.SandboxExtensions
import BealeCollatz.TrustedCore
import BealeCollatz.OrbitFejerCancel
import BealeFramework_v4_1_3
import BealeCollatz.Theorems54to76
open BealeCollatz.TrustedCore

-- Audits core definitions and ensures zero sorryAx or native compiler trust axioms appear
#print axioms collatz
#print axioms syracuseOdd
-- Add `#print axioms <theorem_name>` for your main theorems in BealeFramework_v4_1_3 and OrbitFejerCancel
#print axioms BealeCollatz.Door4Closure.tree_trunk_phase_vanish
#print axioms BealeCollatz.Door4Closure.mod24_two_step_both_branches
#print axioms BealeCollatz.Door4Closure.sibling_branch_contraction
#print axioms BealeCollatz.Door4Closure.purist_fejer_to_zero_survivors
#print axioms BealeCollatz.ShellMeasureBridge.rawSurvivorCount_le_abs_budget
#print axioms BealeCollatz.ShellMeasureBridge.rawSurvivorCount_eq_zero_of_budget_lt_one
#print axioms BealeCollatz.ShellMeasureBridge.rawSurvivorCount_eq_zero_of_four_slice_bounds
#print axioms BealeCollatz.ShellMeasureBridge.rawSurvivorCount_le_weight_sum
