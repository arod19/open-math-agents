import OMAStatements.S_mo_334484

-- Problem: mo-334484
-- Upstream: formal-conjectures statements/mo-334484.lean (declaration OMA.S_mo_334484.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. take b = y or a = x for one direction; add the two inequalities for the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334484.main := by
  intro X Y P Q f g x y hx hy
  constructor
  · intro h
    exact ⟨fun a ha => by linarith [h a ha y hy], fun b hb => by linarith [h x hx b hb]⟩
  · rintro ⟨h1, h2⟩ a ha b hb
    linarith [h1 a ha, h2 b hb]
