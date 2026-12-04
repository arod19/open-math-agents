import OMAStatements.S_mo_342379

-- Problem: mo-342379
-- Upstream: formal-conjectures statements/mo-342379.lean (declaration OMA.S_mo_342379.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (a c)(b d) = (a d)(b c): at least (1 - eps)^2 on one side, at most eps^2 on the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d he0 he1 h1 h2 h3 h4
  have hac : 1 - ε ≤ a * c := by linarith [(abs_le.mp h1).2]
  have hbd : 1 - ε ≤ b * d := by linarith [(abs_le.mp h4).2]
  have hprod : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  have hle : |a * d| * |b * c| ≤ ε * ε := mul_le_mul h2 h3 (abs_nonneg _) he0
  have habs : (a * d) * (b * c) ≤ |a * d| * |b * c| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hpos : 0 < 1 - ε := by linarith
  have hm : (1 - ε) * (1 - ε) ≤ (a * c) * (b * d) := mul_le_mul hac hbd hpos.le (by linarith)
  nlinarith
