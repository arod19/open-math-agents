import OMAStatements.S_oeis_a331499

-- Problem: A331499: T(n,n-2) = A000108(n-2) + A000108(n-3) for arch configurations.
-- Upstream: formal-conjectures statements/oeis-a331499.lean (declaration OMA.S_oeis_a331499.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Translate Boolean lists to Mathlib Dyck words (true = U, false = D); there are catalan k of
semilength k. A step removes one arch, so the parent has n - 2 arches iff exactly two steps are
taken. The second step lands on a single exterior arch iff its first and last pieces are empty,
so the first step must produce ()v(). This forces w to be one of
  (() a) b (c ())   with   (a) b (c) a Dyck word of semilength n-2 with two or more exterior arches,
  () (y ())         with   y of semilength n-3,
  (() y) ()         with   y of semilength n-3.
Counting: (catalan (n-2) - catalan (n-3)) + 2 catalan (n-3).
-/

namespace OMA.P_oeis_a331499

open OMA.S_oeis_a331499

/-! Bridge between Boolean lists and Mathlib Dyck words (true = U, false = D). -/

def tb : DyckStep → Bool
  | DyckStep.U => true
  | DyckStep.D => false

def fb : Bool → DyckStep
  | true => DyckStep.U
  | false => DyckStep.D

theorem tb_fb (b : Bool) : tb (fb b) = b := by cases b <;> rfl

theorem fb_tb (s : DyckStep) : fb (tb s) = s := by cases s <;> rfl

theorem tb_inj : Function.Injective tb := fun a b h => by rw [← fb_tb a, ← fb_tb b, h]

theorem fb_inj : Function.Injective fb := fun a b h => by rw [← tb_fb a, ← tb_fb b, h]

def toB (P : DyckWord) : List Bool := P.toList.map tb

theorem isDyck_toB (P : DyckWord) : IsDyck (toB P) := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := List.count_map_of_injective P.toList tb tb_inj DyckStep.U
    have h2 := List.count_map_of_injective P.toList tb tb_inj DyckStep.D
    simp only [tb] at h1 h2
    simp only [toB, h1, h2, P.count_U_eq_count_D]
  · have h1 := List.count_map_of_injective (P.toList.take i) tb tb_inj DyckStep.U
    have h2 := List.count_map_of_injective (P.toList.take i) tb tb_inj DyckStep.D
    simp only [tb] at h1 h2
    rw [toB, ← List.map_take, h1, h2]
    exact P.count_D_le_count_U i

def ofB (l : List Bool) (h : IsDyck l) : DyckWord where
  toList := l.map fb
  count_U_eq_count_D := by
    have h1 := List.count_map_of_injective l fb fb_inj true
    have h2 := List.count_map_of_injective l fb fb_inj false
    simp only [fb] at h1 h2
    rw [h1, h2]
    exact h.1
  count_D_le_count_U i := by
    have h1 := List.count_map_of_injective (l.take i) fb fb_inj true
    have h2 := List.count_map_of_injective (l.take i) fb fb_inj false
    simp only [fb] at h1 h2
    rw [← List.map_take, h1, h2]
    exact h.2 i

theorem toB_ofB (l : List Bool) (h : IsDyck l) : toB (ofB l h) = l := by
  simp [toB, ofB, List.map_map, Function.comp_def, tb_fb]

theorem isDyck_iff {l : List Bool} : IsDyck l ↔ ∃ P : DyckWord, toB P = l :=
  ⟨fun h => ⟨ofB l h, toB_ofB l h⟩, fun ⟨P, hP⟩ => hP ▸ isDyck_toB P⟩

theorem toB_add (P Q : DyckWord) : toB (P + Q) = toB P ++ toB Q := by
  show List.map tb (P.toList ++ Q.toList) = _
  rw [List.map_append]
  rfl

theorem toB_nest (P : DyckWord) : toB P.nest = [true] ++ toB P ++ [false] := by
  simp [toB, DyckWord.nest, tb]

theorem toB_inj : Function.Injective toB := fun _ _ h =>
  DyckWord.ext ((List.map_injective_iff.mpr tb_inj) h)

theorem length_toB (P : DyckWord) : (toB P).length = 2 * P.semilength := by
  simp [toB, P.two_mul_semilength_eq_length]

/-! Closure properties and decompositions of Dyck lists. -/

theorem isDyck_nil : IsDyck ([] : List Bool) := isDyck_iff.mpr ⟨0, rfl⟩

theorem isDyck_append {a b : List Bool} (ha : IsDyck a) (hb : IsDyck b) : IsDyck (a ++ b) := by
  obtain ⟨P, rfl⟩ := isDyck_iff.mp ha
  obtain ⟨Q, rfl⟩ := isDyck_iff.mp hb
  exact isDyck_iff.mpr ⟨P + Q, toB_add P Q⟩

theorem isDyck_nest {a : List Bool} (ha : IsDyck a) : IsDyck ([true] ++ a ++ [false]) := by
  obtain ⟨P, rfl⟩ := isDyck_iff.mp ha
  exact isDyck_iff.mpr ⟨P.nest, toB_nest P⟩

theorem isDyck_tf : IsDyck [true, false] := by
  simpa using isDyck_nest isDyck_nil

theorem isDyck_step_form {u v x : List Bool} (hu : IsDyck u) (hv : IsDyck v) (hx : IsDyck x) :
    IsDyck ([true] ++ u ++ [false] ++ v ++ [true] ++ x ++ [false]) := by
  have := isDyck_append (isDyck_nest hu) (isDyck_append hv (isDyck_nest hx))
  simpa using this

theorem exists_last_aux : ∀ n : ℕ, ∀ P : DyckWord, P.semilength = n → P ≠ 0 →
    ∃ S C : DyckWord, P = S + C.nest := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hP
    have hd := DyckWord.nest_insidePart_add_outsidePart hP
    by_cases ho : P.outsidePart = 0
    · refine ⟨0, P.insidePart, ?_⟩
      rw [zero_add]
      conv_lhs => rw [← hd]
      rw [ho, add_zero]
    · obtain ⟨S, C, hSC⟩ :=
        ih _ (hn ▸ DyckWord.semilength_outsidePart_lt hP) P.outsidePart rfl ho
      exact ⟨P.insidePart.nest + S, C, by rw [add_assoc, ← hSC, hd]⟩

theorem dyck_first {l : List Bool} (hl : IsDyck l) (hne : l ≠ []) :
    ∃ a r, IsDyck a ∧ IsDyck r ∧ l = [true] ++ a ++ [false] ++ r := by
  obtain ⟨P, rfl⟩ := isDyck_iff.mp hl
  have hP : P ≠ 0 := by
    rintro rfl
    exact hne rfl
  refine ⟨toB P.insidePart, toB P.outsidePart, isDyck_toB _, isDyck_toB _, ?_⟩
  conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart hP]
  rw [toB_add, toB_nest]

theorem dyck_last {l : List Bool} (hl : IsDyck l) (hne : l ≠ []) :
    ∃ s c, IsDyck s ∧ IsDyck c ∧ l = s ++ [true] ++ c ++ [false] := by
  obtain ⟨P, rfl⟩ := isDyck_iff.mp hl
  have hP : P ≠ 0 := by
    rintro rfl
    exact hne rfl
  obtain ⟨S, C, hSC⟩ := exists_last_aux _ P rfl hP
  refine ⟨toB S, toB C, isDyck_toB _, isDyck_toB _, ?_⟩
  rw [hSC, toB_add, toB_nest]
  simp

theorem dyck_head {v : List Bool} (hv : IsDyck v) (hne : v ≠ []) : ∃ v1, v = true :: v1 := by
  obtain ⟨a, r, -, -, rfl⟩ := dyck_first hv hne
  exact ⟨_, rfl⟩

theorem dyck_wrap {l : List Bool} (hl : IsDyck l) (hne : l ≠ []) :
    ∃ mid, l = [true] ++ mid ++ [false] := by
  obtain ⟨a, r, -, hr, rfl⟩ := dyck_first hl hne
  by_cases hr0 : r = []
  · subst hr0
    exact ⟨a, by simp⟩
  · obtain ⟨s, c, -, -, rfl⟩ := dyck_last hr hr0
    exact ⟨a ++ [false] ++ s ++ [true] ++ c, by simp⟩

/-! Every nonempty proper prefix of a nested word has more `true` than `false`. -/

theorem sp {q : List Bool} (hq : IsDyck q) {i : ℕ} (hi0 : 0 < i) (hi : i < q.length + 2) :
    (([true] ++ q ++ [false]).take i).count false < (([true] ++ q ++ [false]).take i).count true := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j ≤ q.length := by omega
  have e : ([true] ++ q ++ [false]).take (j + 1) = true :: q.take j := by
    simp [List.take_append_of_le_length hj]
  rw [e]
  have := hq.2 j
  simp
  omega

theorem no_bal_prefix {q e r : List Bool} (hq : IsDyck q) (h : [true] ++ q ++ [false] = e ++ r)
    (he : e ≠ []) (hr : r ≠ []) (hb : e.count true = e.count false) : False := by
  have hlen : e.length < q.length + 2 := by
    have h1 := congrArg List.length h
    simp at h1
    have : 0 < r.length := List.length_pos_of_ne_nil hr
    omega
  have hpos : 0 < e.length := List.length_pos_of_ne_nil he
  have key := sp hq hpos hlen
  rw [h, List.take_left] at key
  omega

/-! Steps. -/

theorem step_len {w w' : List Bool} (h : Step w w') : w.length = w'.length + 2 := by
  obtain ⟨u, v, x, -, -, -, rfl, rfl⟩ := h
  simp
  omega

theorem rtg_len {w p : List Bool} (h : Relation.ReflTransGen Step w p) : p.length ≤ w.length := by
  induction h with
  | refl => exact le_refl _
  | tail _ hs ih =>
    have := step_len hs
    omega

theorem second_step {w1 p : List Bool} (hs : Step w1 p) (hp : OneExterior p) :
    ∃ v', IsDyck v' ∧ w1 = [true, false] ++ v' ++ [true, false] := by
  obtain ⟨u, v, x, hu, hv, hx, rfl, rfl⟩ := hs
  obtain ⟨q, hq, hpq⟩ := hp
  have hu0 : u = [] := by
    by_contra hne
    exact no_bal_prefix hq (e := u) (r := [true] ++ v ++ [false] ++ x)
      (by rw [← hpq]; simp) hne (by simp) hu.1
  subst hu0
  have hx0 : x = [] := by
    by_contra hne
    exact no_bal_prefix hq (e := [true] ++ v ++ [false]) (r := x)
      (by rw [← hpq]; simp) (by simp) hne (by simp [hv.1])
  subst hx0
  exact ⟨v, hv, by simp⟩

theorem ends_tf {pre x v' : List Bool} (hx : IsDyck x) (hne : x ≠ [])
    (h : pre ++ x = v' ++ [true, false]) : ∃ x0, IsDyck x0 ∧ x = x0 ++ [true, false] := by
  obtain ⟨s, c, hs, hc, rfl⟩ := dyck_last hx hne
  by_cases hc0 : c = []
  · subst hc0
    exact ⟨s, hs, by simp⟩
  · exfalso
    obtain ⟨s', c', -, -, rfl⟩ := dyck_last hc hc0
    have := congrArg List.reverse h
    simp at this

theorem two_steps {u v x v' : List Bool} (hu : IsDyck u) (hv : IsDyck v) (hx : IsDyck x)
    (hv' : IsDyck v') (h : u ++ [true] ++ v ++ [false] ++ x = [true, false] ++ v' ++ [true, false]) :
    IsDyck ([true] ++ u ++ [false] ++ v ++ [true] ++ x ++ [false]) ∧
    ∃ p, Relation.ReflTransGen Step ([true] ++ u ++ [false] ++ v ++ [true] ++ x ++ [false]) p ∧
      OneExterior p ∧ p.length = v'.length + 2 := by
  refine ⟨isDyck_step_form hu hv hx, [true] ++ v' ++ [false], ?_, ⟨v', hv', rfl⟩, by simp⟩
  refine Relation.ReflTransGen.head (b := u ++ [true] ++ v ++ [false] ++ x)
    ⟨u, v, x, hu, hv, hx, rfl, rfl⟩ ?_
  refine Relation.ReflTransGen.single ⟨[], v', [], isDyck_nil, hv', isDyck_nil, ?_, ?_⟩
  · rw [h]
    simp
  · simp

/-! The three families. -/

def ga (l : List Bool) : List Bool := [true, true, false] ++ l.tail.dropLast ++ [true, false, false]

def gb (l : List Bool) : List Bool := [true, false, true] ++ l ++ [true, false, false]

def gc (l : List Bool) : List Bool := [true, true, false] ++ l ++ [false, true, false]

def Dy (k : ℕ) : Set (List Bool) := {l | IsDyck l ∧ l.length = 2 * k}

def Aset (k : ℕ) : Set (List Bool) := {l | IsDyck l ∧ l.length = 2 * k ∧ ¬ OneExterior l}

def Nset (k : ℕ) : Set (List Bool) := {l | IsDyck l ∧ l.length = 2 * k ∧ OneExterior l}

def Sset (n k : ℕ) : Set (List Bool) :=
  {w : List Bool | w.length = 2 * n ∧ IsDyck w ∧
    ∃ p, Relation.ReflTransGen Step w p ∧ OneExterior p ∧ p.length = 2 * k}

theorem ga_wrap (mid : List Bool) :
    ga ([true] ++ mid ++ [false]) = [true, true, false] ++ mid ++ [true, false, false] := by
  simp [ga]

theorem forward {m : ℕ} {w : List Bool} (hw : w ∈ Sset (m + 3) (m + 1)) :
    w ∈ ga '' Aset (m + 1) ∪ gb '' Dy m ∪ gc '' Dy m := by
  obtain ⟨hwl, -, p, hr, hp, hpl⟩ := hw
  rcases hr.cases_head with rfl | ⟨w1, h1, hr1⟩
  · omega
  rcases hr1.cases_head with rfl | ⟨w2, h2, hr2⟩
  · have := step_len h1
    omega
  rcases hr2.cases_head with rfl | ⟨w3, h3, hr3⟩
  swap
  · have := step_len h1
    have := step_len h2
    have := step_len h3
    have := rtg_len hr3
    omega
  obtain ⟨v', hv', hw1⟩ := second_step h2 hp
  obtain ⟨u, v, x, hu, hv, hx, rfl, rfl⟩ := h1
  by_cases hu0 : u = []
  · subst hu0
    by_cases hv0 : v = []
    · subst hv0
      have hxv : x = v' ++ [true, false] := by simpa using hw1
      subst hxv
      refine Or.inl (Or.inr ⟨v', ⟨hv', ?_⟩, by simp [gb]⟩)
      simp at hwl
      omega
    · exfalso
      obtain ⟨v1, rfl⟩ := dyck_head hv hv0
      simp at hw1
  · obtain ⟨a0, r0, ha0, hr0, rfl⟩ := dyck_first hu hu0
    by_cases ha00 : a0 = []
    · subst ha00
      by_cases hx0 : x = []
      · subst hx0
        by_cases hv0 : v = []
        · subst hv0
          refine Or.inr ⟨r0, ⟨hr0, ?_⟩, by simp [gc]⟩
          simp at hwl
          omega
        · exfalso
          obtain ⟨s, c, -, -, rfl⟩ := dyck_last hv hv0
          have := congrArg List.reverse hw1
          simp at this
      · obtain ⟨x0, hx0d, rfl⟩ := ends_tf hx hx0 hw1
        refine Or.inl (Or.inl ⟨[true] ++ (r0 ++ [false] ++ v ++ [true] ++ x0) ++ [false],
          ⟨?_, ?_, ?_⟩, ?_⟩)
        · have e : [true] ++ (r0 ++ [false] ++ v ++ [true] ++ x0) ++ [false] =
              [true] ++ r0 ++ [false] ++ v ++ [true] ++ x0 ++ [false] := by simp
          rw [e]
          exact isDyck_step_form hr0 hv hx0d
        · simp at hwl ⊢
          omega
        · rintro ⟨q, hq, hq'⟩
          exact no_bal_prefix hq (e := [true] ++ r0 ++ [false]) (r := v ++ [true] ++ x0 ++ [false])
            (by rw [← hq']; simp) (by simp) (by simp) (by simp [hr0.1])
        · rw [ga_wrap]
          simp
    · exfalso
      obtain ⟨a1, rfl⟩ := dyck_head ha0 ha00
      simp at hw1

theorem backward {m : ℕ} {w : List Bool} (hw : w ∈ ga '' Aset (m + 1) ∪ gb '' Dy m ∪ gc '' Dy m) :
    w ∈ Sset (m + 3) (m + 1) := by
  rcases hw with (⟨d, ⟨hd, hdl, hdo⟩, rfl⟩ | ⟨y, ⟨hy, hyl⟩, rfl⟩) | ⟨y, ⟨hy, hyl⟩, rfl⟩
  · have hne : d ≠ [] := by
      rintro rfl
      simp at hdl
    obtain ⟨a, r, ha, hr, rfl⟩ := dyck_first hd hne
    have hr0 : r ≠ [] := by
      rintro rfl
      exact hdo ⟨a, ha, by simp⟩
    obtain ⟨s, c, hs, hc, rfl⟩ := dyck_last hr hr0
    have e : ga ([true] ++ a ++ [false] ++ (s ++ [true] ++ c ++ [false])) =
        [true] ++ ([true, false] ++ a) ++ [false] ++ s ++ [true] ++ (c ++ [true, false]) ++ [false] := by
      rw [show [true] ++ a ++ [false] ++ (s ++ [true] ++ c ++ [false]) =
        [true] ++ (a ++ [false] ++ s ++ [true] ++ c) ++ [false] by simp, ga_wrap]
      simp
    have hv' : IsDyck (a ++ [true] ++ s ++ [false] ++ c) := by
      have := isDyck_append ha (isDyck_append (isDyck_nest hs) hc)
      simpa using this
    obtain ⟨h1, p, h2, h3, h4⟩ := two_steps (isDyck_append isDyck_tf ha) hs
      (isDyck_append hc isDyck_tf) hv' (by simp)
    rw [e]
    simp at hdl
    refine ⟨?_, h1, p, h2, h3, ?_⟩
    · simp
      omega
    · rw [h4]
      simp
      omega
  · obtain ⟨h1, p, h2, h3, h4⟩ := two_steps (u := []) (v := []) (x := y ++ [true, false]) isDyck_nil
      isDyck_nil (isDyck_append hy isDyck_tf) hy (by simp)
    have e : gb y = [true] ++ [] ++ [false] ++ [] ++ [true] ++ (y ++ [true, false]) ++ [false] := by
      simp [gb]
    rw [e]
    refine ⟨?_, h1, p, h2, h3, ?_⟩
    · simp
      omega
    · omega
  · obtain ⟨h1, p, h2, h3, h4⟩ := two_steps (u := [true, false] ++ y) (v := []) (x := [])
      (isDyck_append isDyck_tf hy) isDyck_nil isDyck_nil hy (by simp)
    have e : gc y = [true] ++ ([true, false] ++ y) ++ [false] ++ [] ++ [true] ++ [] ++ [false] := by
      simp [gc]
    rw [e]
    refine ⟨?_, h1, p, h2, h3, ?_⟩
    · simp
      omega
    · omega

theorem Sset_eq (m : ℕ) : Sset (m + 3) (m + 1) = ga '' Aset (m + 1) ∪ gb '' Dy m ∪ gc '' Dy m :=
  Set.ext fun _ => ⟨forward, backward⟩

/-! Counting. -/

theorem Dy_eq_range (k : ℕ) :
    Dy k = Set.range (fun P : {P : DyckWord // P.semilength = k} => toB P.1) := by
  ext l
  constructor
  · rintro ⟨hl, hlen⟩
    obtain ⟨P, rfl⟩ := isDyck_iff.mp hl
    refine ⟨⟨P, ?_⟩, rfl⟩
    rw [length_toB] at hlen
    omega
  · rintro ⟨⟨P, hP⟩, rfl⟩
    exact ⟨isDyck_toB P, by rw [length_toB, hP]⟩

theorem ncard_Dy (k : ℕ) : (Dy k).ncard = catalan k := by
  rw [Dy_eq_range, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun P Q h => Subtype.ext (toB_inj h)), Set.ncard_univ,
    Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]

theorem Dy_finite (k : ℕ) : (Dy k).Finite := by
  rw [Dy_eq_range]
  exact Set.finite_range _

theorem Aset_finite (k : ℕ) : (Aset k).Finite :=
  (Dy_finite k).subset fun _ h => ⟨h.1, h.2.1⟩

def nestL (y : List Bool) : List Bool := [true] ++ y ++ [false]

theorem nestL_inj : Function.Injective nestL := fun a b h => by
  simpa [nestL] using h

theorem Nset_eq (m : ℕ) : Nset (m + 1) = nestL '' Dy m := by
  ext l
  constructor
  · rintro ⟨-, hlen, q, hq, rfl⟩
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    simp at hlen
    omega
  · rintro ⟨y, ⟨hy, hylen⟩, rfl⟩
    refine ⟨isDyck_nest hy, ?_, y, hy, rfl⟩
    simp [nestL]
    omega

theorem Aset_card (m : ℕ) : (Aset (m + 1)).ncard + catalan m = catalan (m + 1) := by
  have hU : Aset (m + 1) ∪ Nset (m + 1) = Dy (m + 1) := by
    ext l
    simp only [Aset, Nset, Dy, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint (Aset (m + 1)) (Nset (m + 1)) := by
    rw [Set.disjoint_left]
    rintro l ⟨-, -, h⟩ ⟨-, -, h'⟩
    exact h h'
  have hNf : (Nset (m + 1)).Finite := (Dy_finite (m + 1)).subset fun _ h => ⟨h.1, h.2.1⟩
  have h := Set.ncard_union_eq hdisj (Aset_finite _) hNf
  rw [hU, ncard_Dy, Nset_eq, Set.ncard_image_of_injective _ nestL_inj, ncard_Dy] at h
  omega

theorem ga_injOn (k : ℕ) : Set.InjOn ga (Aset (k + 1)) := by
  rintro l1 ⟨h1, len1, -⟩ l2 ⟨h2, len2, -⟩ heq
  have ne1 : l1 ≠ [] := by
    rintro rfl
    simp at len1
  have ne2 : l2 ≠ [] := by
    rintro rfl
    simp at len2
  obtain ⟨m1, rfl⟩ := dyck_wrap h1 ne1
  obtain ⟨m2, rfl⟩ := dyck_wrap h2 ne2
  rw [ga_wrap, ga_wrap] at heq
  simp at heq
  rw [heq]

theorem gb_inj : Function.Injective gb := fun a b h => by
  simpa [gb] using h

theorem gc_inj : Function.Injective gc := fun a b h => by
  simpa [gc] using h

theorem ncard_main (m : ℕ) :
    (Sset (m + 3) (m + 1)).ncard = catalan (m + 1) + catalan m := by
  have hdab : Disjoint (ga '' Aset (m + 1)) (gb '' Dy m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨l, ⟨hl, hlen, -⟩, rfl⟩ ⟨y, -, hy⟩
    have ne : l ≠ [] := by
      rintro rfl
      simp at hlen
    obtain ⟨mid, rfl⟩ := dyck_wrap hl ne
    rw [ga_wrap] at hy
    simp [gb] at hy
  have hdc : Disjoint (ga '' Aset (m + 1) ∪ gb '' Dy m) (gc '' Dy m) := by
    rw [Set.disjoint_left]
    rintro _ (⟨l, ⟨hl, hlen, -⟩, rfl⟩ | ⟨y, -, rfl⟩) ⟨z, -, hz⟩
    · have ne : l ≠ [] := by
        rintro rfl
        simp at hlen
      obtain ⟨mid, rfl⟩ := dyck_wrap hl ne
      rw [ga_wrap] at hz
      have := congrArg List.reverse hz
      simp [gc] at this
    · simp [gb, gc] at hz
  have fa : (ga '' Aset (m + 1)).Finite := (Aset_finite _).image _
  have fb' : (gb '' Dy m).Finite := (Dy_finite _).image _
  have fc : (gc '' Dy m).Finite := (Dy_finite _).image _
  rw [Sset_eq, Set.ncard_union_eq hdc (fa.union fb') fc, Set.ncard_union_eq hdab fa fb',
    (ga_injOn m).ncard_image, Set.ncard_image_of_injective _ gb_inj,
    Set.ncard_image_of_injective _ gc_inj, ncard_Dy]
  have := Aset_card m
  omega

end OMA.P_oeis_a331499

theorem OMA.solution : type_of% @OMA.S_oeis_a331499.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 2 = m + 1 := by omega
  have e2 : m + 3 - 3 = m := by omega
  rw [e1, e2]
  exact OMA.P_oeis_a331499.ncard_main m
