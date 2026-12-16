import Target

namespace HalfPlaneSeries

open PowerSeries

theorem equations_equivalent (A : PowerSeries ℤ) :
    (A = 1 + 2 * X * A + 4 * X^2 * A^2 + 3 * X^3 * A^3 + X^4 * A^4) ↔
    (1 + X * A)^2 = 1 + X + X * (1 + X * A)^5 := by
  let x : PowerSeries ℤ := X
  let polynomial := 1 + 2 * x * A + 4 * x^2 * A^2 + 3 * x^3 * A^3 + x^4 * A^4
  change (A = polynomial) ↔ (1 + x * A)^2 = 1 + x + x * (1 + x * A)^5
  have difference : (1 + x * A)^2 - (1 + x + x * (1 + x * A)^5) =
      x * (2 + x * A) * (A - polynomial) := by
    dsimp [polynomial]
    ring
  have xNonzero : x ≠ 0 := X_ne_zero
  have factorNonzero : 2 + x * A ≠ 0 := by
    intro h
    have atZero := congrArg constantCoeff h
    change constantCoeff (2 + X * A) = constantCoeff (0 : PowerSeries ℤ) at atZero
    rw [show (2 : PowerSeries ℤ) = (1 : PowerSeries ℤ) + 1 by ring] at atZero
    simp only [map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero, map_zero] at atZero
    norm_num at atZero
  rw [← sub_eq_zero (a := A) (b := polynomial), ← sub_eq_zero (a := (1 + x * A)^2),
    difference, mul_eq_zero]
  simp [xNonzero, factorNonzero]

end HalfPlaneSeries
