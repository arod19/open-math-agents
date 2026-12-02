import OMAStatements.S_mo_239319

-- Problem: mo-239319
-- Upstream: formal-conjectures statements/mo-239319.lean (declaration OMA.S_mo_239319.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. g' = -t g and g'' = (t^2 - 1) g; the Laplacian of F is (x^2+y^2+z^2-3) F.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hF : ∀ a b c, OMA.S_mo_239319.F a b c =
      OMA.S_mo_239319.g a * OMA.S_mo_239319.g b * OMA.S_mo_239319.g c := fun _ _ _ => rfl
  simp only [hF]
  set G := OMA.S_mo_239319.g with hG
  have hg1 : ∀ t, HasDerivAt G (-t * G t) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).div_const 2).neg.exp
    exact this.congr_deriv (by rw [hG]; simp only [OMA.S_mo_239319.g, Pi.neg_apply]; push_cast; ring)
  have hg2 : ∀ t, HasDerivAt (fun t => -t * G t) ((t ^ 2 - 1) * G t) t := by
    intro t
    exact ((hasDerivAt_id' t).neg.mul (hg1 t)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have d1x : deriv (fun t => G t * G y * G z) = fun t => -t * G t * G y * G z :=
    funext fun t => (((hg1 t).mul_const _).mul_const _).deriv
  have d2x : deriv (fun t => -t * G t * G y * G z) x = (x ^ 2 - 1) * G x * G y * G z :=
    (((hg2 x).mul_const _).mul_const _).deriv
  have d1y : deriv (fun t => G x * G t * G z) = fun t => G x * (-t * G t) * G z :=
    funext fun t => (((hg1 t).const_mul _).mul_const _).deriv
  have d2y : deriv (fun t => G x * (-t * G t) * G z) y = G x * ((y ^ 2 - 1) * G y) * G z :=
    (((hg2 y).const_mul _).mul_const _).deriv
  have d1z : deriv (fun t => G x * G y * G t) = fun t => G x * G y * (-t * G t) :=
    funext fun t => ((hg1 t).const_mul _).deriv
  have d2z : deriv (fun t => G x * G y * (-t * G t)) z = G x * G y * ((z ^ 2 - 1) * G z) :=
    ((hg2 z).const_mul _).deriv
  rw [d1x, d2x, d1y, d2y, d1z, d2z]
  ring
