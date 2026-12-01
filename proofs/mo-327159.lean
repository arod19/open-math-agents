import OMAStatements.S_mo_327159

-- Problem: mo-327159
-- Upstream: formal-conjectures statements/mo-327159.lean (declaration OMA.S_mo_327159.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compare real and imaginary parts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, sq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
