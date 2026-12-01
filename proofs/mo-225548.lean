import OMAStatements.S_mo_225548

-- Problem: mo-225548
-- Upstream: formal-conjectures statements/mo-225548.lean (declaration OMA.S_mo_225548.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (1 + k^2) z^2 = 1: the imaginary part forces re z * im z = 0, and re z = 0 makes the real part negative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im] at hre him
  have hxy : z.re * z.im = 0 := by
    have h2 : (1 + k ^ 2) * (z.re * z.im) = 0 := by linear_combination him / 2
    rcases mul_eq_zero.mp h2 with h1 | h1
    · nlinarith [sq_nonneg k]
    · exact h1
  rcases mul_eq_zero.mp hxy with hx | hy
  · rw [hx] at hre
    nlinarith [sq_nonneg k, sq_nonneg z.im, mul_nonneg (sq_nonneg k) (sq_nonneg z.im)]
  · exact hy
