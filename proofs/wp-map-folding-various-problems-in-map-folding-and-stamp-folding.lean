import OMAStatements.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding

-- Problem: exact small stamp-folding counts
-- Upstream: formal-conjectures statements/wp-map-folding-various-problems-in-map-folding-and-stamp-folding.lean (declaration OMA.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Every function in the statement is a computable list function, so the kernel evaluates both
list equalities directly by decide.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem OMA.solution :
    type_of% @OMA.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding.main := by
  decide
