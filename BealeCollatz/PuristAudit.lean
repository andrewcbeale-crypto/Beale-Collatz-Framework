import BealeCollatz.TrustedCore
import BealeCollatz.OrbitFejerCancel
import BealeFramework_v4_1_3

open BealeCollatz.TrustedCore

-- Audits core definitions and ensures zero sorryAx or native compiler trust axioms appear
#print axioms collatz
#print axioms syracuseOdd
-- Add `#print axioms <theorem_name>` for your main theorems in BealeFramework_v4_1_3 and OrbitFejerCancel
