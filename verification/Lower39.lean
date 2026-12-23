-- SPDX-License-Identifier: MIT
import Enumeration
import Separation
namespace NRG

theorem no_meeting : ∀ c, EvenBall home c → ¬OddBall hard c :=
  checked_disjoint 16777213 (by decide) separation

theorem lower39 :
    Walk hard home 39 ∧ ∀ n, Walk hard home n → 39 ≤ n :=
  hard39 no_meeting

theorem necessary (r : Nat) (bound : Global r) : 39 ≤ r := by
  obtain ⟨n,le,p⟩ := bound hard ⟨39,run_walk home word39⟩
  exact Nat.le_trans (lower39.2 n p) le

theorem finish (upper : Global 39) : Exact 39 :=
  ⟨upper,hard,⟨39,run_walk home word39⟩,lower39.2⟩

theorem exact_if_full (choose : B → List Bool)
    (full : ∀ b, Reach b → colour b.grip=0 →
      Marked (squareChart choose) (normal choose b) 38) : Exact 39 :=
  concrete39 choose full no_meeting

#print axioms lower39
#print axioms necessary
#print axioms exact_if_full
end NRG
