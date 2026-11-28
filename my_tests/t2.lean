import Mathlib

example (x : ℝ) :
    2*x ≤ x^2 + 1 := by
  nlinarith [sq_nonneg (x - 1)]

example (x y : ℝ)
  (h: x+y=10) :
  x*y ≤ 25 := by
  nlinarith [sq_nonneg (x - 5), sq_nonneg (y - 5), h]

example (x y : ℝ)
    (h: x+y=10) :
    x*y ≤ 25 := by
  calc
    x*y = x*(10-x) := by
      have hy : y = 10 - x := by linarith
      rw [hy]
    _ = 10*x - x^2 := by ring
    _ ≤ 25 := by nlinarith [sq_nonneg (x - 5)]


example (x y : ℝ)
  (h1: x+y=6)
  (h2: y ≤ 2) :
  x*y ≤ 8 := by

  have h3: x - y ≥  2 := by
    linarith

  have h4: (x - y)^2 ≥ 4 := by
    nlinarith [sq_nonneg (x - y -2)]

  have h5 : 4 * (x * y) =
      (x + y)^2 - (x - y)^2 := by
    ring

  rw [h1] at h5
  linarith [h4, h5]

  example (x y : ℝ)
    (h1 : x + y = 8)
    (h2 : x ≥ 5) :
    x^2 + y^2 ≥ 34 := by
    sorry
