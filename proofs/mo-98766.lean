import OMAStatements.S_mo_98766

-- Problem: mo-98766
-- Upstream: formal-conjectures statements/mo-98766.lean (declaration OMA.S_mo_98766.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p divides r or s, so equals it; cancel and q equals the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_98766.main := by
  intro p q r s hp hq hr hs h
  have hp' : p ∣ r * s := dvd_trans (dvd_mul_right p q) h
  rcases (Nat.Prime.dvd_mul hp).mp hp' with h1 | h1
  · have e1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp h1
    subst e1
    have : q ∣ s := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq hs).mp this]
  · have e1 : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).mp h1
    subst e1
    have : q ∣ r := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [mul_comm r p] at h)
    rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp this, mul_comm]
