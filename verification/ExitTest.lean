-- SPDX-License-Identifier: MIT
import Exit
import RawTail
namespace NRG
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem twoSteps : checkExit rawTail 2862546 = true := by native_decide
#print axioms twoSteps
theorem full39 (all : ContainsHoles rawTail 2862546) : Global 39 :=
  upper_of_exit _ _ all twoSteps
#print axioms full39
end NRG
