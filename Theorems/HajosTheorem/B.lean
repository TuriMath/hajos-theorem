import Mathlib

/-!
# Hajós's theorem — statement B (Gauss, blind formalizer)

Source (Wikipedia, "Hajós's theorem"; G. Hajós, Math. Z. 47 (1941)):
> In group theory, Hajós's theorem states that if a finite abelian group is expressed as the
> Cartesian product of simplexes, that is, sets of the form {e, a, a², …, a^{s-1}} where e is the
> identity element, then at least one of the factors is a subgroup.

Mapping, one line per part of the quote:
* "a finite abelian group"               ↦ `G : Type`, `[CommGroup G]`, `[Fintype G]` (written multiplicatively, `e = 1`).
* "the factors" (finitely many, ≥ 1)     ↦ factors indexed by `i : Fin n`, with `0 < n`.
* "sets {e, a, a², …, a^{s-1}}"          ↦ `simplex (a i) (s i) = {x | ∃ k < s i, x = a i ^ k}`, with `1 ≤ s i`
                                           (so `e = a i ^ 0` is listed); each factor has its own `a i`, `s i`.
* "G is expressed as the Cartesian product of the factors"
                                         ↦ `IsFactorization`: every `g : G` equals `∏ i, f i` for exactly one
                                           choice `f` with `f i ∈ simplex (a i) (s i)` for all `i`.
* "at least one of the factors"          ↦ `∃ i : Fin n`.
* "is a subgroup"                        ↦ the subgroup axioms written out: contains `1`, closed under `*`,
                                           closed under `⁻¹` (`IsSubgroupSet`).

Repeated powers (when `s i` exceeds the order of `a i`) are allowed: the factor is just the set.
-/

namespace TuriMath.HajosTheorem.B

/-- The "simplex" `{e, a, a², …, a^{s-1}}` as a set. -/
def simplex {G : Type} [Monoid G] (a : G) (s : ℕ) : Set G :=
  {x | ∃ k < s, x = a ^ k}

/-- `A 0, …, A (n-1)` factor `G`: each `g` is `∏ i, f i` with `f i ∈ A i`, in exactly one way. -/
def IsFactorization {G : Type} [CommGroup G] {n : ℕ} (A : Fin n → Set G) : Prop :=
  ∀ g : G, ∃! f : Fin n → G, (∀ i, f i ∈ A i) ∧ ∏ i, f i = g

/-- The subgroup axioms for a subset, written out. -/
def IsSubgroupSet {G : Type} [Group G] (S : Set G) : Prop :=
  (1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ x ∈ S, x⁻¹ ∈ S)

/-- **Hajós's theorem.** If a finite abelian group is the direct (factorization) product of
simplexes `{1, a, …, a^{s-1}}`, one of the simplexes is a subgroup. -/
def Statement : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (n : ℕ) (a : Fin n → G) (s : Fin n → ℕ),
    0 < n → (∀ i, 1 ≤ s i) →
    IsFactorization (fun i => simplex (a i) (s i)) →
    ∃ i, IsSubgroupSet (simplex (a i) (s i))

/-! ## Sanity section -/

section Sanity

/-- Shorthand for the cyclic group of order 4, written multiplicatively. -/
abbrev C4 := Multiplicative (ZMod 4)

/-- Generator `ofAdd 1` of `C4`. -/
abbrev g1 : C4 := Multiplicative.ofAdd 1

/-- Concrete case: in `C4 = ⟨g⟩`, `{1, g}` is not a subgroup (`g·g = g²` is missing),
so `IsSubgroupSet` is not vacuous. -/
example : ¬ IsSubgroupSet (simplex g1 2) := by
  rintro ⟨-, hmul, -⟩
  obtain ⟨k, hk, h⟩ := hmul g1 ⟨1, by norm_num, by simp⟩ g1 ⟨1, by norm_num, by simp⟩
  interval_cases k <;> revert h <;> decide

/-- Concrete case: `{1, g²}` is a subgroup of `C4`. -/
theorem simplex_g2_isSubgroupSet : IsSubgroupSet (simplex (g1 ^ 2) 2) := by
  refine ⟨⟨0, by norm_num, by simp⟩, ?_, ?_⟩
  · rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, rfl⟩
    interval_cases i <;> interval_cases j <;>
      first
      | exact ⟨0, by norm_num, by decide⟩
      | exact ⟨1, by norm_num, by decide⟩
  · rintro x ⟨i, hi, rfl⟩
    interval_cases i
    · exact ⟨0, by norm_num, by decide⟩
    · exact ⟨1, by norm_num, by decide⟩

/-- The factors of the main example: `A 0 = {1, g}`, `A 1 = {1, g²}`. -/
abbrev exA : Fin 2 → C4 := ![g1, g1 ^ 2]
abbrev exS : Fin 2 → ℕ := ![2, 2]

/-- Membership in a simplex is a bounded search, so it is decidable. -/
local instance decMemSimplex (a : C4) (s : ℕ) (x : C4) : Decidable (x ∈ simplex a s) :=
  inferInstanceAs (Decidable (∃ k < s, x = a ^ k))

/-- `∃!` over a finite type is decidable (unfolded to `∃ x, p x ∧ ∀ y, p y → y = x`). -/
local instance decExistsUniqueFintype {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    Decidable (∃! x, p x) :=
  inferInstanceAs (Decidable (∃ x, p x ∧ ∀ y, p y → y = x))

/-- All hypotheses hold at once: `C4 = {1, g} · {1, g²}` is a factorization (n = 2, s = 2, 2).
For instance g³ = g · g² in exactly one way. -/
example : IsFactorization (fun i => simplex (exA i) (exS i)) := by
  unfold IsFactorization
  decide

/-- The other hypotheses of the example, and its conclusion (here `A 1 = {1, g²}` is the subgroup). -/
example : 0 < 2 ∧ (∀ i, 1 ≤ exS i) ∧ ∃ i, IsSubgroupSet (simplex (exA i) (exS i)) := by
  refine ⟨by norm_num, by decide, 1, ?_⟩
  exact simplex_g2_isSubgroupSet

/-- A non-example: `{1, g}` twice does not factor `C4` (only 3 distinct products, missing g³). -/
example : ¬ IsFactorization (fun _ : Fin 2 => simplex g1 2) := by
  unfold IsFactorization
  decide

/-- Trivial case n = 1: the whole group `C4 = {1, g, g², g³}` is a single factor. -/
example : IsFactorization (fun _ : Fin 1 => simplex g1 4) := by
  unfold IsFactorization
  decide

end Sanity

end TuriMath.HajosTheorem.B
