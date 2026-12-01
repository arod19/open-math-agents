import OMAStatements.S_mo_416266

-- Problem: mo-416266
-- Upstream: formal-conjectures statements/mo-416266.lean (declaration OMA.S_mo_416266.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |H| and |K| divide |G|, and |K| does not divide |H|, so |G| is at least 2 |H|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have h2 : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  rw [hH] at h1
  rw [hK] at h2
  obtain ⟨m, hm⟩ := h1
  have hpos : 0 < Nat.card G := Nat.card_pos
  omega
