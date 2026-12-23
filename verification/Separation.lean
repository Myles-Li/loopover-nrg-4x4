-- SPDX-License-Identifier: MIT
import Lower
namespace NRG
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- Lean evaluates both searches using its own definitions from Lower.lean.
-- No table, hash digest or search outcome is imported from an external file.
theorem separation : checkMeet 18 16777213 = true := by native_decide
#print axioms separation
end NRG
