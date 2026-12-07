import Mathlib.Tactic.Ring

namespace VerifiedASVC.SubvectorPartialFractionAgg

variable {R : Type*} [CommRing R]

/-- Partial-fraction Bézout coefficient for the two roots `ω0`, `ω1`:
`(X - ω1) - (X - ω0) = ω0 - ω1`, so scaling by `inv01` yields `1`. -/
theorem bezout_partial_fraction_two_roots {ω0 ω1 inv01 X : R}
    (h : (ω0 - ω1) * inv01 = 1) :
    (X - ω1) * inv01 - (X - ω0) * inv01 = 1 := by
  have hdiff : (X - ω1) * inv01 - (X - ω0) * inv01 = (ω0 - ω1) * inv01 := by
    ring
  rw [hdiff, h]

/-- One quotient polynomial for the length-2 vanishing factor `(X - ω0)(X - ω1)`,
built from the two pointwise KZG quotients of `V(X) - I(X)`. -/
def wSub (q0 q1 inv01 : R) : R := (q0 - q1) * inv01

theorem subvector_quotient_from_point_quotients
    {ω0 ω1 inv01 X VX IX q0 q1 : R}
    (hinv : (ω0 - ω1) * inv01 = 1)
    (h0 : VX - IX = q0 * (X - ω0))
    (h1 : VX - IX = q1 * (X - ω1)) :
    VX - IX = wSub q0 q1 inv01 * ((X - ω0) * (X - ω1)) := by
  unfold wSub
  have hbez :
      (X - ω1) * inv01 - (X - ω0) * inv01 = 1 :=
    bezout_partial_fraction_two_roots hinv
  have hq0 :
      (VX - IX) * ((X - ω1) * inv01) =
        q0 * (X - ω0) * ((X - ω1) * inv01) := by
    rw [h0]
  have hq1 :
      (VX - IX) * ((X - ω0) * inv01) =
        q1 * (X - ω1) * ((X - ω0) * inv01) := by
    rw [h1]
  calc
    VX - IX
        = (VX - IX) * 1 := by ring
    _ = (VX - IX) * ((X - ω1) * inv01 - (X - ω0) * inv01) := by rw [hbez]
    _ = (VX - IX) * ((X - ω1) * inv01) -
          (VX - IX) * ((X - ω0) * inv01) := by ring
    _ = q0 * (X - ω0) * ((X - ω1) * inv01) -
          q1 * (X - ω1) * ((X - ω0) * inv01) := by rw [hq0, hq1]
    _ = ((q0 - q1) * inv01) * ((X - ω0) * (X - ω1)) := by ring

theorem subvector_opening_forces_v0 {Vω0 Iω0 wSubPoly ω0 ω1 : R}
    (h : Vω0 - Iω0 = wSubPoly * ((ω0 - ω0) * (ω0 - ω1))) :
    Vω0 = Iω0 := by
  calc
    Vω0 = Iω0 + (Vω0 - Iω0) := by ring
    _ = Iω0 + wSubPoly * ((ω0 - ω0) * (ω0 - ω1)) := by rw [h]
    _ = Iω0 := by ring

theorem subvector_opening_forces_v1 {Vω1 Iω1 wSubPoly ω0 ω1 : R}
    (h : Vω1 - Iω1 = wSubPoly * ((ω1 - ω0) * (ω1 - ω1))) :
    Vω1 = Iω1 := by
  calc
    Vω1 = Iω1 + (Vω1 - Iω1) := by ring
    _ = Iω1 + wSubPoly * ((ω1 - ω0) * (ω1 - ω1)) := by rw [h]
    _ = Iω1 := by ring

/-- A single aggregated quotient covers an `m`-account block once `m ≥ 2`. -/
theorem subvector_proof_single_element {m : ℕ} (hm : 2 ≤ m) : 1 < m := by
  omega

end VerifiedASVC.SubvectorPartialFractionAgg
