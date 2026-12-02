import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2
import Mathlib

namespace A245211Notes

lemma three_unit_edges (a b c d : ZMod 5) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hab : 2 * b + 1 = a) (hbc : 2 * c + 1 = b) (hcd : 2 * d + 1 = c) :
    a = 4 ∧ d = 4 := by
  have checked : ∀ a b c d : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      2 * b + 1 = a → 2 * c + 1 = b → 2 * d + 1 = c → a = 4 ∧ d = 4 := by decide
  exact checked a b c d ha hb hc hd hab hbc hcd

lemma isolated_mod_five_multiplier {a b c d e f g h m : ZMod 5}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hab : 2 * b + 1 = a) (hbc : 2 * c + 1 = b) (hcd : 2 * d + 1 = c)
    (hde : 2 * e + 1 = m * d)
    (hef : 2 * f + 1 = e) (hfg : 2 * g + 1 = f) (hgh : 2 * h + 1 = g) :
    m = 1 := by
  obtain ⟨_, hd4⟩ := three_unit_edges a b c d ha hb hc hd hab hbc hcd
  obtain ⟨he4, _⟩ := three_unit_edges e f g h he hf hg hh hef hfg hgh
  rw [hd4, he4] at hde
  have checked : ∀ m : ZMod 5, 2 * 4 + 1 = m * 4 → m = 1 := by decide
  exact checked m hde

open Finset

lemma local_multiplier_mod_five (p d : ZMod 119 → ZMod 5)
    (h : ∀ i, 2 * p (i + 1) + 1 = d i * p i) (hp : ∀ i, p i ≠ 0) (j : ZMod 119)
    (hm3 : d (j - 3) = 1) (hm2 : d (j - 2) = 1) (hm1 : d (j - 1) = 1)
    (hp1 : d (j + 1) = 1) (hp2 : d (j + 2) = 1) (hp3 : d (j + 3) = 1) :
    d j = 1 := by
  have h1 := h (j - 3)
  have h2 := h (j - 2)
  have h3 := h (j - 1)
  have h5 := h (j + 1)
  have h6 := h (j + 2)
  have h7 := h (j + 3)
  rw [show j - 3 + 1 = j - 2 by ring, hm3, one_mul] at h1
  rw [show j - 2 + 1 = j - 1 by ring, hm2, one_mul] at h2
  rw [show j - 1 + 1 = j by ring, hm1, one_mul] at h3
  rw [show j + 1 + 1 = j + 2 by ring, hp1, one_mul] at h5
  rw [show j + 2 + 1 = j + 3 by ring, hp2, one_mul] at h6
  rw [show j + 3 + 1 = j + 4 by ring, hp3, one_mul] at h7
  exact isolated_mod_five_multiplier (hp _) (hp _) (hp _) (hp _)
    (hp _) (hp _) (hp _) (hp _) h1 h2 h3 (h j) h5 h6 h7

def modularMultiplier (position : Fin 4 → ZMod 119) (value : Fin 4 → ZMod 5)
    (i : ZMod 119) : ZMod 5 :=
  ∏ k : Fin 4, if position k = i then value k else 1

lemma nearby_weight {position : Fin 4 → ZMod 119} {value : Fin 4 → ZMod 5}
    {p : ZMod 119 → ZMod 5} (hp : ∀ i, p i ≠ 0)
    (h : ∀ i, 2 * p (i + 1) + 1 = modularMultiplier position value i * p i)
    (hv : ∀ i, value i ≠ 1) (v : Fin 4) :
    ∃ w : Fin 4, w ≠ v ∧ ∃ d : ℤ, -3 ≤ d ∧ d ≤ 3 ∧ position w = position v + (d : ZMod 119) := by
  by_contra hw
  push Not at hw
  let j := position v
  have all_missing (d : ℤ) (hd : -3 ≤ d) (hd' : d ≤ 3) (hd0 : d ≠ 0) :
      ∀ k : Fin 4, position k ≠ j + (d : ZMod 119) := by
    intro k
    by_cases hk : k = v
    · subst k
      intro hk
      change j = j + (d : ZMod 119) at hk
      have hcast : (d : ZMod 119) = 0 := by linear_combination -hk
      have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd d 119).mp hcast
      omega
    · exact hw k hk d hd hd'
  have w1 (d : ℤ) (hd : -3 ≤ d) (hd' : d ≤ 3) (hd0 : d ≠ 0) :
      modularMultiplier position value (j + (d : ZMod 119)) = 1 := by
    unfold modularMultiplier
    exact prod_eq_one fun k _ => if_neg (all_missing d hd hd' hd0 k)
  have w0 : modularMultiplier position value j = value v := by
    unfold modularMultiplier
    rw [prod_eq_single v]
    · simp [j]
    · intro k _ hk
      have hne := hw k hk 0 (by decide) (by decide)
      simp at hne
      exact if_neg hne
    · simp
  apply hv v
  rw [← w0]
  apply local_multiplier_mod_five p (modularMultiplier position value) h hp j
  · simpa [sub_eq_add_neg] using w1 (-3) (by decide) (by decide) (by decide)
  · simpa [sub_eq_add_neg] using w1 (-2) (by decide) (by decide) (by decide)
  · simpa [sub_eq_add_neg] using w1 (-1) (by decide) (by decide) (by decide)
  · simpa using w1 1 (by decide) (by decide) (by decide)
  · simpa using w1 2 (by decide) (by decide) (by decide)
  · simpa using w1 3 (by decide) (by decide) (by decide)

lemma pairings_or_stars (R : Fin 4 → Fin 4 → Prop) (hs : Symmetric R)
    (hn : ∀ v, ∃ w, w ≠ v ∧ R v w) :
    (R 0 1 ∧ R 2 3) ∨ (R 0 2 ∧ R 1 3) ∨ (R 0 3 ∧ R 1 2) ∨
    (R 0 1 ∧ R 0 2 ∧ R 0 3) ∨ (R 0 1 ∧ R 1 2 ∧ R 1 3) ∨
    (R 0 2 ∧ R 1 2 ∧ R 2 3) ∨ (R 0 3 ∧ R 1 3 ∧ R 2 3) := by
  have h0 : R 0 1 ∨ R 0 2 ∨ R 0 3 := by
    obtain ⟨w, hw, hr⟩ := hn 0
    fin_cases w
    · exact (hw rfl).elim
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)
  have h1 : R 0 1 ∨ R 1 2 ∨ R 1 3 := by
    obtain ⟨w, hw, hr⟩ := hn 1
    fin_cases w
    · exact Or.inl (hs hr)
    · exact (hw rfl).elim
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)
  have h2 : R 0 2 ∨ R 1 2 ∨ R 2 3 := by
    obtain ⟨w, hw, hr⟩ := hn 2
    fin_cases w
    · exact Or.inl (hs hr)
    · exact Or.inr (Or.inl (hs hr))
    · exact (hw rfl).elim
    · exact Or.inr (Or.inr hr)
  have h3 : R 0 3 ∨ R 1 3 ∨ R 2 3 := by
    obtain ⟨w, hw, hr⟩ := hn 3
    fin_cases w
    · exact Or.inl (hs hr)
    · exact Or.inr (Or.inl (hs hr))
    · exact Or.inr (Or.inr (hs hr))
    · exact (hw rfl).elim
  tauto

def closePositions (x y : ZMod 119) : Prop :=
  ∃ d : ℤ, -3 ≤ d ∧ d ≤ 3 ∧ y = x + (d : ZMod 119)

lemma closePositions_symm : Symmetric closePositions := by
  intro x y
  rintro ⟨d, hmin, hmax, rfl⟩
  refine ⟨-d, by omega, by omega, ?_⟩
  rw [Int.cast_neg]
  ring

lemma modular_weight_support {position : Fin 4 → ZMod 119} {value : Fin 4 → ZMod 5}
    {p : ZMod 119 → ZMod 5} (hp : ∀ i, p i ≠ 0)
    (h : ∀ i, 2 * p (i + 1) + 1 = modularMultiplier position value i * p i)
    (hv : ∀ i, value i ≠ 1) :
    let R := fun v w => closePositions (position v) (position w)
    (R 0 1 ∧ R 2 3) ∨ (R 0 2 ∧ R 1 3) ∨ (R 0 3 ∧ R 1 2) ∨
    (R 0 1 ∧ R 0 2 ∧ R 0 3) ∨ (R 0 1 ∧ R 1 2 ∧ R 1 3) ∨
    (R 0 2 ∧ R 1 2 ∧ R 2 3) ∨ (R 0 3 ∧ R 1 3 ∧ R 2 3) := by
  exact pairings_or_stars _ (fun _ _ h => closePositions_symm h) (nearby_weight hp h hv)

end A245211Notes


namespace A245211Cycle119

abbrev Position := ZMod 119
abbrev Placement := Position × Position × Position

def offsets : List Position := [-3, -2, -1, 0, 1, 2, 3]

def pairPlacements (a : Position) (pos : ℕ) : List Placement :=
  offsets.flatMap fun d =>
    [(a, (pos : Position), (pos : Position) + d),
     ((pos : Position), a, (pos : Position) + d),
     ((pos : Position), (pos : Position) + d, a)]

def starPlacements (a : Position) : List Placement :=
  offsets.flatMap fun b => offsets.flatMap fun c =>
    [(a, b, c), (a, a + b, a + c), (a + b, a, a + c), (a + b, a + c, a)]

def placementsForOffset (a : Position) : List Placement :=
  ((List.range 119).flatMap (pairPlacements a)) ++ starPlacements a

def weight (t : Placement) (i q : ℕ) : ℕ :=
  (((if 0 = i then 3 else 1) * (if 1 = i then 43691 else 1) % q) *
    ((if t.1.val = i then 43 else 1) * (if t.2.1.val = i then 823679683 else 1) % q) *
    (if t.2.2.val = i then (143162553165560959297 : ℕ) % q else 1)) % q

def seed (t : Placement) (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let (b, power) := seed t q i
    ((weight t i q * b + power) % q, (2 * power) % q)

def walk (t : Placement) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, i, x =>
    x != 0 && walk t q fuel (i + 1) (((weight t i q * x + q - 1) * ((q + 1) / 2)) % q)

def feasible (t : Placement) (q : ℕ) : Bool :=
  walk t q 119 0 (seed t q 119).1

def rejects (t : Placement) : Bool :=
  !(feasible t 5 && feasible t 11 && feasible t 13 && feasible t 19)

def certificateFor (a : Position) : Bool := (placementsForOffset a).all rejects

open A245211Notes (closePositions closePositions_symm)

lemma close_has_offset {x y : Position} (h : closePositions x y) :
    ∃ d ∈ offsets, y = x + d := by
  obtain ⟨d, hlo, hhi, rfl⟩ := h
  refine ⟨(d : Position), ?_, rfl⟩
  interval_cases d <;> simp [offsets]

lemma close_origin {x : Position} (h : closePositions 0 x) : x ∈ offsets := by
  obtain ⟨d, hd, he⟩ := close_has_offset h
  simpa [he] using hd

lemma placement_support_cover (a b c : Position)
    (h : (closePositions 0 a ∧ closePositions b c) ∨
      (closePositions 0 b ∧ closePositions a c) ∨
      (closePositions 0 c ∧ closePositions a b) ∨
      (closePositions 0 a ∧ closePositions 0 b ∧ closePositions 0 c) ∨
      (closePositions 0 a ∧ closePositions a b ∧ closePositions a c) ∨
      (closePositions 0 b ∧ closePositions a b ∧ closePositions b c) ∨
      (closePositions 0 c ∧ closePositions a c ∧ closePositions b c)) :
    ∃ z ∈ offsets, (a, b, c) ∈ placementsForOffset z := by
  have in_range (x : Position) : x.val ∈ List.range 119 := List.mem_range.mpr (ZMod.val_lt x)
  rcases h with ⟨ha, hc⟩ | ⟨hb, hc⟩ | ⟨hc, hb⟩ | ⟨ha, hb, hc⟩ |
    ⟨ha, hb, hc⟩ | ⟨hb, ha, hc⟩ | ⟨hc, ha, hb⟩
  · obtain ⟨d, hd, rfl⟩ := close_has_offset hc
    refine ⟨a, close_origin ha, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨b.val, in_range b, List.mem_flatMap.mpr ⟨d, hd, ?_⟩⟩)⟩
    simp [ZMod.natCast_zmod_val]
  · obtain ⟨d, hd, rfl⟩ := close_has_offset hc
    refine ⟨b, close_origin hb, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨a.val, in_range a, List.mem_flatMap.mpr ⟨d, hd, ?_⟩⟩)⟩
    simp [ZMod.natCast_zmod_val]
  · obtain ⟨d, hd, rfl⟩ := close_has_offset hb
    refine ⟨c, close_origin hc, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨a.val, in_range a, List.mem_flatMap.mpr ⟨d, hd, ?_⟩⟩)⟩
    simp [ZMod.natCast_zmod_val]
  · exact ⟨a, close_origin ha, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b, close_origin hb,
        List.mem_flatMap.mpr ⟨c, close_origin hc, by simp⟩⟩)⟩
  · obtain ⟨d, hd, rfl⟩ := close_has_offset hb
    obtain ⟨e, he, rfl⟩ := close_has_offset hc
    exact ⟨a, close_origin ha, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩)⟩
  · obtain ⟨d, hd, rfl⟩ := close_has_offset (closePositions_symm ha)
    obtain ⟨e, he, rfl⟩ := close_has_offset hc
    exact ⟨b, close_origin hb, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩)⟩
  · obtain ⟨d, hd, rfl⟩ := close_has_offset (closePositions_symm ha)
    obtain ⟨e, he, rfl⟩ := close_has_offset (closePositions_symm hb)
    exact ⟨c, close_origin hc, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩)⟩

open Finset

lemma seed_power (t : Placement) (q r : ℕ) :
    ((seed t q r).2 : ZMod q) = (2 : ZMod q) ^ r := by
  induction r with
  | zero => simp [seed]
  | succ r ih =>
    rcases hs : seed t q r with ⟨b, pw⟩
    rw [hs] at ih
    simp [seed, hs, ZMod.natCast_mod, pow_succ', ← ih]

lemma seed_cast_step (t : Placement) (q r : ℕ) :
    ((seed t q (r + 1)).1 : ZMod q) =
      (weight t r q : ZMod q) * ((seed t q r).1 : ZMod q) + (2 : ZMod q) ^ r := by
  have hpw := seed_power t q r
  rcases hs : seed t q r with ⟨b, pw⟩
  rw [hs] at hpw
  simp [seed, hs, ZMod.natCast_mod, ← hpw]

lemma seed_matches_cycle (t : Placement) (q : ℕ) (x : ℕ → ZMod q)
    (h : ∀ i < 119, 2 * x (i + 1) + 1 = (weight t i q : ZMod q) * x i)
    (r : ℕ) (hr : r ≤ 119) :
    ((seed t q r).1 : ZMod q) + (2 : ZMod q) ^ r * x r =
      (∏ i ∈ range r, (weight t i q : ZMod q)) * x 0 := by
  induction r with
  | zero => simp [seed]
  | succ r ih =>
    have hrec := h r (by omega)
    have hprev := ih (by omega)
    rw [seed_cast_step, pow_succ, prod_range_succ]
    linear_combination (weight t r q : ZMod q) * hprev + (2 : ZMod q) ^ r * hrec

lemma feasible_of_residue_cycle (t : Placement) (q : ℕ) (hq : Odd q)
    (x : ℕ → ZMod q) (hnz : ∀ i < 119, x i ≠ 0)
    (hcycle : ∀ i < 119, 2 * x (i + 1) + 1 = (weight t i q : ZMod q) * x i)
    (hclosed : x 119 = x 0)
    (hprod : (∏ i ∈ range 119, (weight t i q : ZMod q)) = (2 : ZMod q) ^ 119 + 1) :
    feasible t q = true := by
  have hq0 : 0 < q := hq.pos
  have hinverse : (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
    have hdiv : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨u, hu⟩ := hq; omega
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self, zero_add]
      using congrArg (Nat.cast : ℕ → ZMod q) hdiv
  have hseed := seed_matches_cycle t q x hcycle 119 le_rfl
  rw [hclosed, hprod] at hseed
  have hs : ((seed t q 119).1 : ZMod q) = x 0 := by linear_combination hseed
  have hloop (fuel i z : ℕ) (hbound : i + fuel ≤ 119) (hz : (z : ZMod q) = x i) :
      walk t q fuel i z = true := by
    induction fuel generalizing i z with
    | zero => rfl
    | succ fuel ih =>
      have hil : i < 119 := by omega
      have hzne : z ≠ 0 := by
        rintro rfl
        exact hnz i hil (by simpa using hz.symm)
      have hsub : 1 ≤ weight t i q * z + q := by omega
      have hsuc :
          ((((weight t i q * z + q - 1) * ((q + 1) / 2)) % q : ℕ) : ZMod q) = x (i + 1) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, Nat.cast_one, hz]
        linear_combination -((((q + 1) / 2 : ℕ) : ZMod q)) * hcycle i hil +
          x (i + 1) * hinverse
      simpa [walk, hzne] using ih (i + 1) _ (by omega) hsuc
  exact hloop 119 0 _ le_rfl hs

def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * powModFuel m fuel (b * b % m) (e / 2) % m
    else powModFuel m fuel (b * b % m) (e / 2)

theorem powModFuel_eq (m : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → powModFuel m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powModFuel]
  | succ fuel ih =>
    intro b e he
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [powModFuel]
    · have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul, sq]
      by_cases h1 : e % 2 = 1
      · simp only [powModFuel, h0, h1, if_false, if_true, ih _ _ hhalf]
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2
        omega
      · simp only [powModFuel, h0, h1, if_false, ih _ _ hhalf]
        rw [hsq]
        congr 2
        omega

/-- Lucas' primality test, with the modular powers evaluated by `powModFuel`. -/
theorem prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hbound : p < 2 ^ 128)
    (hL : ∀ x ∈ L, x.Prime) (hprod : L.prod = p - 1)
    (h1 : powModFuel p 128 a (p - 1) = 1)
    (h2 : ∀ q ∈ L, powModFuel p 128 a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powModFuel_eq p 128 a (p - 1) (by omega)] at h1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    have hmem : q ∈ L :=
      mem_list_primes_of_dvd_prod hq.prime (fun x hx => (hL x hx).prime) (hprod ▸ hqd)
    apply h2 q hmem
    rw [powModFuel_eq p 128 a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by omega)] at h
    exact h



def natWeight (u v : Position) (t : Placement) (i : Position) : ℕ :=
  (if u = i then 3 else 1) * (if v = i then 43691 else 1) *
  (if t.1 = i then 43 else 1) * (if t.2.1 = i then 823679683 else 1) *
  (if t.2.2 = i then 143162553165560959297 else 1)

lemma split_off_prime {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {q m : ℕ} (hq : q.Prime) (hprod : (∏ i, d i) = q * m) :
    ∃ a : ι, ∃ rem : ι → ℕ, (∀ i, d i = (if a = i then q else 1) * rem i) ∧
      (∏ i, rem i) = m := by
  have hqdiv : q ∣ ∏ i, d i := by rw [hprod]; exact dvd_mul_right q m
  obtain ⟨a, _, c, hc⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
  let rem : ι → ℕ := fun i => if a = i then c else d i
  have hpoint (i : ι) : d i = (if a = i then q else 1) * rem i := by
    by_cases hai : a = i
    · subst i
      simpa [rem] using hc
    · simp [rem, hai]
  have hsplit : (∏ i, d i) = q * ∏ i, rem i := by
    simp only [hpoint, prod_mul_distrib]
    rw [prod_ite_eq, if_pos (mem_univ _)]
  refine ⟨a, rem, hpoint, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
  rw [← hsplit, hprod]

lemma prime_43691 : Nat.Prime 43691 :=
  prime_of_lucas _ 6 [2, 5, 17, 257] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma prime_1153613 : Nat.Prime 1153613 :=
  prime_of_lucas _ 2 [2, 2, 288403] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma prime_823679683 : Nat.Prime 823679683 :=
  prime_of_lucas _ 7 [2, 3, 7, 17, 1153613] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_1153613 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

lemma prime_143162553165560959297 : Nat.Prime 143162553165560959297 :=
  prime_of_lucas _ 10 [2, 2, 2, 2, 2, 2, 3, 7, 7, 17, 43, 109, 347, 14197, 38767]
    (by norm_num) (by norm_num) (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

lemma five_weights (d : Position → ℕ) (h : (∏ i, d i) = 2 ^ 119 + 1) :
    ∃ u v : Position, ∃ t : Placement, ∀ i, d i = natWeight u v t i := by
  rw [show (2 : ℕ) ^ 119 + 1 =
    3 * (43691 * (43 * (823679683 * (143162553165560959297 * 1)))) by norm_num] at h
  obtain ⟨u, r1, h1, p1⟩ := split_off_prime d Nat.prime_three h
  obtain ⟨v, r2, h2, p2⟩ := split_off_prime r1 prime_43691 p1
  obtain ⟨a, r3, h3, p3⟩ := split_off_prime r2 (by decide : Nat.Prime 43) p2
  obtain ⟨b, r4, h4, p4⟩ := split_off_prime r3 prime_823679683 p3
  obtain ⟨c, r5, h5, p5⟩ := split_off_prime r4 prime_143162553165560959297 p4
  have hlast (i : Position) : r5 i = 1 := by
    have hd := dvd_prod_of_mem r5 (mem_univ i)
    rw [p5] at hd
    exact Nat.dvd_one.mp hd
  refine ⟨u, v, (a, b, c), ?_⟩
  intro i
  rw [h1 i, h2 i, h3 i, h4 i, h5 i, hlast i, mul_one]
  dsimp only [natWeight]
  ring

lemma shift_weight (u v : Position) (t : Placement) (i : Position) :
    natWeight u v t (i + u) =
      natWeight 0 (v - u) (t.1 - u, t.2.1 - u, t.2.2 - u) i := by
  have hs (x : Position) : (x = i + u) ↔ (x - u = i) := sub_eq_iff_eq_add.symm
  simp only [natWeight, hs, sub_self]

lemma cast_conditional_one {q m : ℕ} {c : Prop} [Decidable c] (h : (m : ZMod q) = 1) :
    ((if c then m else 1 : ℕ) : ZMod q) = 1 := by split <;> simp_all

lemma second_slot (v : Position) (t : Placement) (x : Position → ZMod 3)
    (hn : ∀ i, x i ≠ 0) (hc : ∀ i, 2 * x (i + 1) + 1 = (natWeight 0 v t i : ZMod 3) * x i) :
    v = 1 := by
  have h0 := hc 0
  have hzero : (natWeight 0 v t 0 : ZMod 3) = 0 := by
    simp only [natWeight, if_true, Nat.cast_mul, Nat.cast_ofNat,
      show (3 : ZMod 3) = 0 by decide, zero_mul]
  rw [zero_add, hzero, zero_mul] at h0
  have hlookup : ∀ z : ZMod 3, 2 * z + 1 = 0 → z = 1 := by decide
  have hx1 := hlookup (x 1) h0
  by_contra hv
  have h1 := hc 1
  simp only [natWeight, if_neg (by decide : (0 : Position) ≠ 1), if_neg hv, Nat.cast_mul,
    Nat.cast_one, one_mul, cast_conditional_one (by decide : (43 : ZMod 3) = 1),
    cast_conditional_one (by decide : (823679683 : ZMod 3) = 1),
    cast_conditional_one (by decide : (143162553165560959297 : ZMod 3) = 1), hx1] at h1
  have hlookup2 : ∀ z : ZMod 3, 2 * z + 1 = 1 → z = 0 := by decide
  exact hn _ (hlookup2 _ h1)

lemma cast_weight_matches (t : Placement) (q i : ℕ) (hi : i < 119) :
    (weight t i q : ZMod q) = (natWeight 0 1 t (i : Position) : ZMod q) := by
  have hval (v : Position) : v.val = i ↔ v = (i : Position) := by
    constructor
    · intro h
      rw [← ZMod.natCast_zmod_val v, h]
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have h0 : 0 = i ↔ (0 : Position) = (i : Position) := by simpa using hval 0
  have h1 := hval (1 : Position)
  rw [show (1 : Position).val = 1 by decide] at h1
  simp only [weight, natWeight, Nat.cast_mul, Nat.cast_ite, ZMod.natCast_mod, h0, h1, hval]
  ring

lemma total_natWeight (t : Placement) :
    (∏ i : Position, natWeight 0 1 t i) = 2 ^ 119 + 1 := by
  simp only [natWeight, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]
  norm_num

lemma weight_product_cast (t : Placement) (q : ℕ) :
    (∏ i ∈ range 119, (weight t i q : ZMod q)) = (2 : ZMod q) ^ 119 + 1 := by
  calc
    _ = ∏ i ∈ range 119, (natWeight 0 1 t (i : Position) : ZMod q) := by
      apply prod_congr rfl
      intro i hi
      exact cast_weight_matches t q i (mem_range.mp hi)
    _ = ∏ i : Fin 119, (natWeight 0 1 t (i.val : Position) : ZMod q) := by
      exact (Fin.prod_univ_eq_prod_range (fun i => (natWeight 0 1 t (i : Position) : ZMod q)) 119).symm
    _ = ∏ i : Position, (natWeight 0 1 t i : ZMod q) := by
      change (∏ i : Position, (natWeight 0 1 t (i.val : Position) : ZMod q)) = _
      simp only [ZMod.natCast_zmod_val]
    _ = _ := by rw [← Nat.cast_prod, total_natWeight, Nat.cast_add, Nat.cast_pow]; norm_num

lemma cast_conditional_value {q m : ℕ} {w : ZMod q} {c : Prop} [Decidable c]
    (h : (m : ZMod q) = w) : ((if c then m else 1 : ℕ) : ZMod q) = if c then w else 1 := by
  split <;> simp_all

def positionsModFive (a b c : Position) : Fin 4 → Position := ![0, a, b, c]

def valuesModFive : Fin 4 → ZMod 5 := ![3, 3, 3, 2]

lemma modfive_multiplier (a b c i : Position) :
    (natWeight 0 1 (a,b,c) i : ZMod 5) =
      A245211Notes.modularMultiplier (positionsModFive a b c) valuesModFive i := by
  simp only [natWeight, Nat.cast_mul, cast_conditional_one (by decide : (43691 : ZMod 5) = 1),
    cast_conditional_value (by decide : (43 : ZMod 5) = 3),
    cast_conditional_value (by decide : (823679683 : ZMod 5) = 3),
    cast_conditional_value (by decide : (143162553165560959297 : ZMod 5) = 2),
    Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one, mul_one]
  simp only [A245211Notes.modularMultiplier, positionsModFive, valuesModFive, Fin.prod_univ_succ]
  by_cases h0 : (0 : Position) = i <;> by_cases ha : a = i <;>
    by_cases hb : b = i <;> by_cases hc : c = i <;> simp [h0, ha, hb, hc, mul_assoc]

lemma placement_of_modfive (a b c : Position) (x : Position → ZMod 5)
    (hx : ∀ i, x i ≠ 0) (hc : ∀ i, 2 * x (i + 1) + 1 = (natWeight 0 1 (a,b,c) i : ZMod 5) * x i) :
    ∃ z ∈ offsets, (a, b, c) ∈ placementsForOffset z := by
  have hm (i : Position) := modfive_multiplier a b c i
  simp only [hm] at hc
  have hv : ∀ i, valuesModFive i ≠ 1 := by decide
  have hs := A245211Notes.modular_weight_support hx hc hv
  apply placement_support_cover
  simpa [positionsModFive] using hs

lemma feasible_of_weight_walk (t : Placement) (q : ℕ) (hq : Odd q)
    (x : Position → ZMod q) (hnz : ∀ i, x i ≠ 0)
    (hstep : ∀ i, 2 * x (i + 1) + 1 = (natWeight 0 1 t i : ZMod q) * x i) :
    feasible t q = true := by
  apply feasible_of_residue_cycle t q hq (fun i : ℕ => x i)
  · intro i _
    exact hnz _
  · intro i hi
    push_cast
    rw [cast_weight_matches t q i hi]
    exact hstep (i : Position)
  · change x ((119 : ℕ) : ZMod 119) = x ((0 : ℕ) : ZMod 119)
    rw [ZMod.natCast_self, Nat.cast_zero]
  · exact weight_product_cast t q

theorem finite_claim_of_certificates (certificates : ∀ z ∈ offsets, certificateFor z = true) :
    ∀ d : Fin 119 → ℕ, (∏ i, d i) = 2 ^ 119 + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin 119 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False := by
  intro d hd h
  obtain ⟨u, v, t, he⟩ := five_weights d hd
  let t' : Placement := (t.1 - u, t.2.1 - u, t.2.2 - u)
  have rotated (q : ℕ) (hq : q ∈ ({3, 5, 11, 13, 19} : Finset ℕ)) :
      ∃ x : Position → ZMod q, (∀ i, x i ≠ 0) ∧
        ∀ i, 2 * x (i + 1) + 1 = (natWeight 0 (v - u) t' i : ZMod q) * x i := by
    obtain ⟨x, hx, hr⟩ := h q hq
    let y : Position → ZMod q := x
    have hr' : ∀ i : Position, 2 * y (i + 1) + 1 = (d i : ZMod q) * y i := hr
    refine ⟨fun i => y (i + u), fun i => hx _, ?_⟩
    intro i
    change 2 * y (i + 1 + u) + 1 = (natWeight 0 (v - u) t' i : ZMod q) * y (i + u)
    rw [show i + 1 + u = i + u + 1 by ring, ← shift_weight u v t, ← he]
    exact hr' (i + u)
  obtain ⟨x3, h3, hr3⟩ := rotated 3 (by decide)
  have hv := second_slot (v - u) t' x3 h3 hr3
  simp only [hv] at rotated
  obtain ⟨x5, h5, hr5⟩ := rotated 5 (by decide)
  obtain ⟨z, hz, hplace⟩ := placement_of_modfive t'.1 t'.2.1 t'.2.2 x5 h5 hr5
  have bad := List.all_eq_true.mp (certificates z hz) t' hplace
  have goodFive := feasible_of_weight_walk t' 5 (by decide) x5 h5 hr5
  obtain ⟨x11, h11, hr11⟩ := rotated 11 (by decide)
  have goodEleven := feasible_of_weight_walk t' 11 (by decide) x11 h11 hr11
  obtain ⟨x13, h13, hr13⟩ := rotated 13 (by decide)
  have goodThirteen := feasible_of_weight_walk t' 13 (by decide) x13 h13 hr13
  obtain ⟨x19, h19, hr19⟩ := rotated 19 (by decide)
  have goodNineteen := feasible_of_weight_walk t' 19 (by decide) x19 h19 hr19
  simp [rejects, goodFive, goodEleven, goodThirteen, goodNineteen] at bad

def tokens (t : Placement) : List (ℕ × ℕ) :=
  [(0, 3), (1, 43691), (t.1.val, 43), (t.2.1.val, 823679683),
    (t.2.2.val, 143162553165560959297)]

def fastSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], b => 2 ^ b - 1
  | (j, w) :: rest, b =>
    if b = 0 then 0
    else fastSum rest b + (w - 1) * fastSum rest (min j b)

def fastFeasible (t : Placement) (q : ℕ) : Bool :=
  walk t q 119 0 (fastSum (tokens t) 119 % q)

def fastRejects (t : Placement) : Bool :=
  !(fastFeasible t 5 && fastFeasible t 11 && fastFeasible t 13 && fastFeasible t 19)

def fastCertificateFor (a : Position) : Bool := (placementsForOffset a).all fastRejects

def tokenProduct {R : Type*} [CommRing R] (l : List (ℕ × ℕ))
    (P : ℕ → Prop) [DecidablePred P] : R :=
  (l.map fun t => if P t.1 then (t.2 : R) else 1).prod

lemma product_at_indices {R : Type*} [CommRing R] (l : List (ℕ × ℕ))
    (n i : ℕ) (h : ∀ uv ∈ l, uv.1 < n) :
    (∏ j ∈ Ico (i + 1) n, tokenProduct (R := R) l (· = j)) =
      tokenProduct (R := R) l (i < ·) := by
  induction l with
  | nil => simp [tokenProduct]
  | cons v l ih =>
    have hv : v.1 < n := h v (by simp)
    have htail : ∀ uv ∈ l, uv.1 < n := fun uv hu => h uv (by simp [hu])
    simp only [tokenProduct, List.map_cons, List.prod_cons, prod_mul_distrib]
    rw [prod_ite_eq]
    have hrec := ih htail
    simp only [tokenProduct] at hrec
    rw [hrec]
    simp [mem_Ico, hv, Nat.succ_le_iff]

lemma fastSum_formula {R : Type*} [CommRing R] (l : List (ℕ × ℕ))
    (h : ∀ uv ∈ l, 1 ≤ uv.2) (n : ℕ) :
    (fastSum l n : R) = ∑ i ∈ range n, (2 : R) ^ i * tokenProduct (R := R) l (i < ·) := by
  induction l generalizing n with
  | nil =>
    simp only [fastSum, tokenProduct, List.map_nil, List.prod_nil, mul_one,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hh := geom_sum_mul_add (1 : R) n
    simp only [mul_one, one_add_one_eq_two (R := R)] at hh
    linear_combination -hh
  | cons v l ih =>
    by_cases hz : n = 0
    · subst n
      simp [fastSum]
    have hw : 1 ≤ v.2 := h v (by simp)
    have hl : ∀ uv ∈ l, 1 ≤ uv.2 := fun uv hu => h uv (by simp [hu])
    have hfilter : (range n).filter (· < v.1) = range (min v.1 n) := by
      ext j
      simp [lt_min_iff, and_comm]
    let f (i : ℕ) : R := (2 : R) ^ i * tokenProduct (R := R) l (i < ·)
    calc
      _ = (∑ j ∈ range n, f j) + ((v.2 : R) - 1) * ∑ j ∈ range (min v.1 n), f j := by
        simp only [fastSum, if_neg hz, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one]
        rw [ih hl n, ih hl (min v.1 n)]
      _ = ∑ j ∈ range n, (f j + (if j < v.1 then ((v.2 : R) - 1) * f j else 0)) := by
        rw [sum_add_distrib, mul_sum, ← hfilter, sum_filter]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i < v.1 <;> simp [f, tokenProduct, hi] <;> ring

lemma dense_seed_expansion (t : Placement) (q r : ℕ) :
    ((seed t q r).1 : ZMod q) =
      ∑ i ∈ range r, (2 : ZMod q) ^ i * ∏ j ∈ Ico (i + 1) r, (weight t j q : ZMod q) := by
  induction r with
  | zero => simp [seed]
  | succ r ih =>
    rw [seed_cast_step, ih, mul_sum, sum_range_succ]
    have hterm : (2 : ZMod q) ^ r * ∏ j ∈ Ico (r + 1) (r + 1), (weight t j q : ZMod q) = 2 ^ r := by
      simp
    rw [hterm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [prod_Ico_succ_top (by have := mem_range.mp hi; omega)]
    ring

lemma weight_tokenProduct (t : Placement) (q i : ℕ) :
    (weight t i q : ZMod q) = tokenProduct (R := ZMod q) (tokens t) (· = i) := by
  simp only [weight, tokenProduct, tokens, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Nat.cast_mul, Nat.cast_ite, ZMod.natCast_mod, Nat.cast_one, mul_one]
  ring

lemma seed_matches_fast (t : Placement) (q : ℕ) :
    ((seed t q 119).1 : ZMod q) = (fastSum (tokens t) 119 : ZMod q) := by
  have hn : ∀ uv ∈ tokens t, uv.1 < 119 := by
    intro uv hm
    fin_cases hm
    · decide
    · decide
    · exact ZMod.val_lt t.1
    · exact ZMod.val_lt t.2.1
    · exact ZMod.val_lt t.2.2
  have hp : ∀ uv ∈ tokens t, 1 ≤ uv.2 := by
    intro uv hm
    fin_cases hm <;> simp
  rw [dense_seed_expansion, fastSum_formula (R := ZMod q) _ hp]
  apply sum_congr rfl
  intro i _
  simp_rw [weight_tokenProduct]
  rw [product_at_indices _ _ _ hn]

lemma fastFeasible_eq (t : Placement) {q : ℕ} (hq : 0 < q) :
    fastFeasible t q = feasible t q := by
  have hs : (seed t q 119).1 < q := by
    change (seed t q (118 + 1)).1 < q
    rw [seed]
    rcases seed t q 118 with ⟨b, p⟩
    exact Nat.mod_lt _ hq
  have h := (ZMod.natCast_eq_natCast_iff' _ _ q).mp (seed_matches_fast t q)
  rw [Nat.mod_eq_of_lt hs] at h
  rw [fastFeasible, feasible, ← h]

lemma fastRejects_eq (t : Placement) : fastRejects t = rejects t := by
  simp only [fastRejects, rejects, fastFeasible_eq _ (by decide : 0 < (5 : ℕ)),
    fastFeasible_eq _ (by decide : 0 < (11 : ℕ)),
    fastFeasible_eq _ (by decide : 0 < (13 : ℕ)),
    fastFeasible_eq _ (by decide : 0 < (19 : ℕ))]

theorem finite_claim_of_fast_certificates (certificates : ∀ z ∈ offsets, fastCertificateFor z = true) :
    ∀ d : Fin 119 → ℕ, (∏ i, d i) = 2 ^ 119 + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin 119 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False := by
  apply finite_claim_of_certificates
  intro z hz
  specialize certificates z hz
  simpa [fastCertificateFor, certificateFor, fastRejects_eq] using certificates

private theorem fastCertificateFor_of_batches (a : Position)
    (pairs : ∀ b : Fin 119, (pairPlacements a b.val).all fastRejects = true)
    (stars : (starPlacements a).all fastRejects = true) : fastCertificateFor a = true := by
  apply List.all_eq_true.mpr
  intro t ht
  change t ∈ (List.range 119).flatMap (pairPlacements a) ++ starPlacements a at ht
  rcases List.mem_append.mp ht with hp | hs
  · obtain ⟨b, hb, ht'⟩ := List.mem_flatMap.mp hp
    exact List.all_eq_true.mp (pairs ⟨b, List.mem_range.mp hb⟩) t ht'
  · exact List.all_eq_true.mp stars t hs

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_minus3 (b : Fin 119) :
    (pairPlacements (-3 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_minus3 : (starPlacements (-3 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_minus2 (b : Fin 119) :
    (pairPlacements (-2 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_minus2 : (starPlacements (-2 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_minus1 (b : Fin 119) :
    (pairPlacements (-1 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_minus1 : (starPlacements (-1 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_plus0 (b : Fin 119) :
    (pairPlacements (0 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_plus0 : (starPlacements (0 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_plus1 (b : Fin 119) :
    (pairPlacements (1 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_plus1 : (starPlacements (1 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_plus2 (b : Fin 119) :
    (pairPlacements (2 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_plus2 : (starPlacements (2 : Position)).all fastRejects = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem batch_plus3 (b : Fin 119) :
    (pairPlacements (3 : Position) b.val).all fastRejects = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem stars_plus3 : (starPlacements (3 : Position)).all fastRejects = true := by
  decide +kernel

theorem all_placement_certificates : ∀ z ∈ offsets, fastCertificateFor z = true := by
  intro z hz
  fin_cases hz
  · exact fastCertificateFor_of_batches _ batch_minus3 stars_minus3
  · exact fastCertificateFor_of_batches _ batch_minus2 stars_minus2
  · exact fastCertificateFor_of_batches _ batch_minus1 stars_minus1
  · exact fastCertificateFor_of_batches _ batch_plus0 stars_plus0
  · exact fastCertificateFor_of_batches _ batch_plus1 stars_plus1
  · exact fastCertificateFor_of_batches _ batch_plus2 stars_plus2
  · exact fastCertificateFor_of_batches _ batch_plus3 stars_plus3

theorem modular_obstruction :
    ∀ d : Fin 119 → ℕ, (∏ i, d i) = 2 ^ 119 + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin 119 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False :=
  finite_claim_of_fast_certificates all_placement_certificates

end A245211Cycle119


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H1 :=
  A245211Cycle119.modular_obstruction
