import OMAStatements.S_mo_392907

-- Problem: mo-392907
-- Upstream: formal-conjectures statements/mo-392907.lean (declaration OMA.S_mo_392907.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Split into f(x - h) - f x and f(x + h) - f x, each at most K |h|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hf x h hh
  have hp : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hp]
  have h1 := hf (x - h) x
  have h2 := hf (x + h) x
  rw [show x - h - x = -h by ring, abs_neg] at h1
  rw [show x + h - x = h by ring] at h2
  calc |f (x - h) + f (x + h) - 2 * f x| = |(f (x - h) - f x) + (f (x + h) - f x)| := by
        congr 1; ring
    _ ≤ |f (x - h) - f x| + |f (x + h) - f x| := abs_add_le _ _
    _ ≤ K * |h| + K * |h| := add_le_add h1 h2
    _ = 2 * K * |h| := by ring
