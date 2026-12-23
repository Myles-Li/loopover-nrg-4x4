-- SPDX-License-Identifier: MIT
import Lower39
import ExitTest
namespace NRG

/-- The only remaining input for the maximum is a one-sided check at depth 36.
    Extraneous entries in the list are allowed. -/
theorem exact_from_36 (all : ContainsHoles rawTail 2862546) : Exact 39 :=
  finish (full39 all)

#print axioms lower39
#print axioms twoSteps
#print axioms exact_from_36
end NRG
