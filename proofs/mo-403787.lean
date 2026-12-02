import OMAStatements.S_mo_403787

-- Problem: mo-403787
-- Upstream: formal-conjectures statements/mo-403787.lean (declaration OMA.S_mo_403787.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (P+iQ)(P-iQ) = 1, so both are units, hence constants; P is their average.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  intro m P Q h
  have hc : (MvPolynomial.C Complex.I : MvPolynomial (Fin m) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h1 : (P + MvPolynomial.C Complex.I * Q) * (P - MvPolynomial.C Complex.I * Q) = 1 := by
    rw [← h]; linear_combination (-Q ^ 2) * hc
  obtain ⟨u, -, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (IsUnit.of_mul_eq_one _ h1)
  obtain ⟨v, -, hv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (IsUnit.of_mul_eq_one_right _ h1)
  refine ⟨(u + v) / 2, ?_⟩
  have h2 : P = MvPolynomial.C (1 / 2 : ℂ) * ((P + MvPolynomial.C Complex.I * Q) + (P - MvPolynomial.C Complex.I * Q)) := by
    have : MvPolynomial.C (1 / 2 : ℂ) * (2 : MvPolynomial (Fin m) ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin m) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    linear_combination (-P) * this
  rw [h2, hu, hv, ← map_add, ← map_mul]
  ring_nf
