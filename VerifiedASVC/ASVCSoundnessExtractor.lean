import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

namespace VerifiedASVC.ASVCSoundnessExtractor

variable {R : Type*} [CommRing R]

/-- `L₀(ω₀) = 1` is never a multiple of `(ω₀ - ω₀) = 0`.
Subtracting `1` is required before `(X - ω₀)` can divide the self-update. -/
theorem naive_self_update_without_minus_one_fails
    [Nontrivial R] (ω0 ω1 inv01 : R)
    (h : (ω0 - ω1) * inv01 = 1) :
    ¬ ∃ q : R, (ω0 - ω1) * inv01 = q * (ω0 - ω0) := by
  rintro ⟨q, hq⟩
  have hzero : ω0 - ω0 = 0 := sub_self ω0
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = (ω0 - ω1) * inv01 := h.symm
      _ = q * (ω0 - ω0) := hq
      _ = q * 0 := by rw [hzero]
      _ = 0 := mul_zero q
  exact one_ne_zero hone

/-- Equal subvector roots collapse the Bézout combination to a single factor,
which is `0` at `X = ω₀` and therefore cannot be `1`. -/
theorem duplicate_subvector_root_blocks_bezout
    [Nontrivial R] (ω0 ω1 : R) (hω : ω0 = ω1) :
    (∀ a b X : R, a * (X - ω1) + b * (X - ω0) = (a + b) * (X - ω0)) ∧
      (∀ a b : R, a * (ω0 - ω1) + b * (ω0 - ω0) ≠ (1 : R)) := by
  refine ⟨?identity, ?blocked⟩
  · intro a b X
    rw [hω]
    ring
  · intro a b h1
    have hsum :
        a * (ω0 - ω1) + b * (ω0 - ω0) = (a + b) * (ω0 - ω0) := by
      rw [hω]
      ring
    have hzero : a * (ω0 - ω1) + b * (ω0 - ω0) = 0 := by
      rw [hsum, sub_self ω0, mul_zero]
    exact one_ne_zero (h1.symm.trans hzero)

/-- Opening the same root twice binds a unique committed value. -/
theorem asvc_value_binding_at_root
    (Vω0 v0 v0' w w' ω0 : R)
    (h : Vω0 - v0 = w * (ω0 - ω0))
    (h' : Vω0 - v0' = w' * (ω0 - ω0)) :
    v0 = v0' := by
  have hzero : ω0 - ω0 = 0 := sub_self ω0
  have hv : Vω0 - v0 = 0 := by rw [h, hzero, mul_zero]
  have hv' : Vω0 - v0' = 0 := by rw [h', hzero, mul_zero]
  have hvEq : Vω0 = v0 := sub_eq_zero.mp hv
  have hvEq' : Vω0 = v0' := sub_eq_zero.mp hv'
  exact hvEq.symm.trans hvEq'

/-- A leaked trapdoor `τ` with a known inverse of `Z(τ)` forges any
subvector opening: the quotient is just the residual times `invZ`. -/
theorem trapdoor_tau_leak_subvector_forgery
    (τ ω0 ω1 invZ Vτ I_fake : R)
    (h : ((τ - ω0) * (τ - ω1)) * invZ = 1) :
    Vτ - I_fake =
      ((Vτ - I_fake) * invZ) * ((τ - ω0) * (τ - ω1)) := by
  calc
    Vτ - I_fake
        = (Vτ - I_fake) * 1 := by ring
    _ = (Vτ - I_fake) * (((τ - ω0) * (τ - ω1)) * invZ) := by rw [h]
    _ = ((Vτ - I_fake) * invZ) * ((τ - ω0) * (τ - ω1)) := by ring

end VerifiedASVC.ASVCSoundnessExtractor
