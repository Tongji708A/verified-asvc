import Mathlib.Tactic.Ring

namespace VerifiedASVC.LagrangeBasisVectorCommit

variable {R : Type*} [CommRing R]

/-- Lagrange basis polynomial that is `1` at `ω0` and `0` at `ω1`,
given a witness `inv01` of `(ω0 - ω1)⁻¹`. -/
def L0 (ω1 inv01 X : R) : R := (X - ω1) * inv01

/-- Lagrange basis polynomial that is `1` at `ω1` and `0` at `ω0`. -/
def L1 (ω0 inv01 X : R) : R := -(X - ω0) * inv01

/-- Degree-at-most-1 interpolant of the length-2 vector `(v0, v1)`. -/
def vecPoly (ω0 ω1 inv01 v0 v1 X : R) : R :=
  v0 * L0 ω1 inv01 X + v1 * L1 ω0 inv01 X

theorem L0_eval_self_one {ω0 ω1 inv01 : R} (h : (ω0 - ω1) * inv01 = 1) :
    L0 ω1 inv01 ω0 = 1 := by
  simp [L0, h]

theorem L0_eval_other_zero (ω1 inv01 : R) : L0 ω1 inv01 ω1 = 0 := by
  unfold L0
  ring

theorem L1_eval_self_one {ω0 ω1 inv01 : R} (h : (ω0 - ω1) * inv01 = 1) :
    L1 ω0 inv01 ω1 = 1 := by
  unfold L1
  have hneg : -(ω1 - ω0) = ω0 - ω1 := by ring
  rw [hneg, h]

theorem L1_eval_other_zero (ω0 inv01 : R) : L1 ω0 inv01 ω0 = 0 := by
  unfold L1
  ring

theorem vecPoly_interpolates_both {ω0 ω1 inv01 v0 v1 : R}
    (h : (ω0 - ω1) * inv01 = 1) :
    vecPoly ω0 ω1 inv01 v0 v1 ω0 = v0 ∧ vecPoly ω0 ω1 inv01 v0 v1 ω1 = v1 := by
  constructor
  · unfold vecPoly
    rw [L0_eval_self_one h, L1_eval_other_zero]
    ring
  · unfold vecPoly
    rw [L0_eval_other_zero, L1_eval_self_one h]
    ring

theorem o1_delta_update_slot0 (ω0 ω1 inv01 v0 v1 dv X : R) :
    vecPoly ω0 ω1 inv01 (v0 + dv) v1 X =
      vecPoly ω0 ω1 inv01 v0 v1 X + dv * L0 ω1 inv01 X := by
  unfold vecPoly
  ring

end VerifiedASVC.LagrangeBasisVectorCommit
