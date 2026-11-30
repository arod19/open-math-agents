import OMAStatements.S_mo_381308

-- Problem: mo-381308
-- Upstream: formal-conjectures statements/mo-381308.lean (declaration OMA.S_mo_381308.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. floor(n + sqrt n) = n + floor(sqrt n), and floor(sqrt) is monotone.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  have key : ∀ n : ℕ, ⌊(n : ℝ) + Real.sqrt n⌋₊ = n + ⌊Real.sqrt n⌋₊ := by
    intro n
    rw [add_comm, Nat.floor_add_natCast (Real.sqrt_nonneg _), add_comm]
  apply strictMono_nat_of_lt_succ
  intro n
  rw [key, key]
  have : ⌊Real.sqrt n⌋₊ ≤ ⌊Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.floor_le_floor (Real.sqrt_le_sqrt (by push_cast; linarith))
  omega
