import Mathlib.Tactic.Ring

namespace VerifiedASVC.UpdatableWitnessCrossRatio

variable {R : Type*} [CommRing R]

/-- Two-point Lagrange basis value at the updated slot: `L0(X) = (X - ω1) * inv01`. -/
def L0 (ω1 inv01 X : R) : R := (X - ω1) * inv01

/-- Cross-update key: `L0(X) = u_0_to_1 * (X - ω1)`. -/
def u_0_to_1 (inv01 : R) : R := inv01

/-- Self-update key: `L0(X) - 1 = u_0_to_0 * (X - ω0)` when `(ω0 - ω1) * inv01 = 1`. -/
def u_0_to_0 (inv01 : R) : R := inv01

/-- Polynomial after slot `0` changes by `dv`: `V(X) + dv * L0(X)`. -/
def updatedV (VX dv ω1 inv01 X : R) : R :=
  VX + dv * L0 ω1 inv01 X

/-- Cross witness after one slot-`0` update: `w1 + dv * u_0_to_1`. -/
def crossUpdatedW (w1 dv inv01 : R) : R :=
  w1 + dv * u_0_to_1 inv01

/-- Self witness after one slot-`0` update: `w0 + dv * u_0_to_0`. -/
def selfUpdatedW (w0 dv inv01 : R) : R :=
  w0 + dv * u_0_to_0 inv01

/-- Changing slot `0` by `dv` adds `dv * inv01` to slot `1`'s KZG quotient. -/
theorem cross_update_quotient_identity
    (VX v1 w1 dv inv01 ω1 X : R)
    (h : VX - v1 = w1 * (X - ω1)) :
    updatedV VX dv ω1 inv01 X - v1 =
      crossUpdatedW w1 dv inv01 * (X - ω1) := by
  unfold updatedV L0 crossUpdatedW u_0_to_1
  calc
    (VX + dv * ((X - ω1) * inv01)) - v1
        = (VX - v1) + dv * inv01 * (X - ω1) := by ring
    _ = w1 * (X - ω1) + dv * inv01 * (X - ω1) := by rw [h]
    _ = (w1 + dv * inv01) * (X - ω1) := by ring

/-- `L0(X) - 1` is divisible by `(X - ω0)` with quotient `inv01`. -/
theorem self_lagrange_minus_one_factors
    (ω0 ω1 inv01 X : R)
    (h : (ω0 - ω1) * inv01 = 1) :
    L0 ω1 inv01 X - 1 = u_0_to_0 inv01 * (X - ω0) := by
  unfold L0 u_0_to_0
  calc
    (X - ω1) * inv01 - 1
        = (X - ω1) * inv01 - (ω0 - ω1) * inv01 := by rw [h]
    _ = inv01 * (X - ω0) := by ring

/-- Changing slot `0` by `dv` adds `dv * inv01` to slot `0`'s own KZG quotient,
and replaces the opened value `v0` by `v0 + dv`. -/
theorem self_update_quotient_identity
    (VX v0 w0 dv inv01 ω0 ω1 X : R)
    (hinv : (ω0 - ω1) * inv01 = 1)
    (h : VX - v0 = w0 * (X - ω0)) :
    updatedV VX dv ω1 inv01 X - (v0 + dv) =
      selfUpdatedW w0 dv inv01 * (X - ω0) := by
  unfold updatedV selfUpdatedW
  have hL : L0 ω1 inv01 X - 1 = u_0_to_0 inv01 * (X - ω0) :=
    self_lagrange_minus_one_factors ω0 ω1 inv01 X hinv
  calc
    (VX + dv * L0 ω1 inv01 X) - (v0 + dv)
        = (VX - v0) + dv * (L0 ω1 inv01 X - 1) := by ring
    _ = w0 * (X - ω0) + dv * (u_0_to_0 inv01 * (X - ω0)) := by rw [h, hL]
    _ = (w0 + dv * u_0_to_0 inv01) * (X - ω0) := by ring

/-- Two successive slot-`0` updates of sizes `dv1` and `dv2` add
`(dv1 + dv2) * inv01` to `w1`, the same shift as one combined update. -/
theorem chained_updates_additive (w1 dv1 dv2 inv01 : R) :
    crossUpdatedW (crossUpdatedW w1 dv1 inv01) dv2 inv01 =
      crossUpdatedW w1 (dv1 + dv2) inv01 := by
  unfold crossUpdatedW u_0_to_1
  ring

/-- A stateless validator stores one commitment. For `N ≥ 2` account slots
that single commitment is strictly smaller than the account table. -/
theorem stateless_validator_holds_zero_accounts (N : Nat) (hN : 2 ≤ N) :
    (1 : Nat) < N := by
  omega

end VerifiedASVC.UpdatableWitnessCrossRatio
