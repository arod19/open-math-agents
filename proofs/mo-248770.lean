import OMAStatements.S_mo_248770

-- Problem: mo-248770
-- Upstream: formal-conjectures statements/mo-248770.lean (declaration OMA.S_mo_248770.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. intersection of a half-plane and a line is convex; the rest is algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨fun c => ?_, fun l hl => ⟨by positivity, by ring⟩⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_setOf_eq] at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
  · rw [hp.2, hq.2]; ring
