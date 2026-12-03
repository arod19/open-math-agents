import OMAStatements.S_mo_433591

-- Problem: mo-433591
-- Upstream: formal-conjectures statements/mo-433591.lean (declaration OMA.S_mo_433591.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. val of a natCast below N recovers it, so the map Fin N to ZMod N is injective between sets of equal size.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  have hinj : Function.Injective (fun i : Fin (n + 3) => ((i.val : ℕ) : ZMod (n + 3))) := by
    intro i j h
    have h2 := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  exact ⟨(ZMod.natCast_self (n + 3)).symm, fun i => Nat.cast_succ i,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩⟩
