import Mathlib

/-!
# Hajós's theorem: statement A (Noether)

Source (Wikipedia, "Hajós's theorem"; Hajós, Math. Z. 47 (1941)):
> In group theory, Hajós's theorem states that if a finite abelian group is expressed as the
> Cartesian product of simplexes, that is, sets of the form $\{e,a,a^2,\dots,a^{s-1}\}$ where
> $e$ is the identity element, then at least one of the factors is a subgroup.
-/

namespace TuriMath.HajosTheorem.A

/-- The "simplex" `{e, a, a², …, a^(s-1)}` as a subset of `G`. -/
def simplex {G : Type} [Monoid G] (a : G) (s : ℕ) : Set G :=
  {x | ∃ k < s, a ^ k = x}

/-- Hajós's theorem.

Source → Lean, one line each:
* "a finite abelian group" → `G : Type` with `[CommGroup G] [Finite G]` (written multiplicatively;
  `Type` rather than an arbitrary universe: every finite group has a copy in `Type`).
* "the Cartesian product of …" with finitely many factors, at least one → `n : ℕ`, `0 < n`,
  factors indexed by `Fin n`.
* "sets of the form {e,a,a²,…,a^(s-1)}" → factor `i` is `simplex (a i) (s i)`, each with its own
  `a i : G` and `s i : ℕ`, `1 ≤ s i`; `e` is `1 : G` (= `a i ^ 0`). Repeated powers are allowed.
* "expressed as the Cartesian product" (a factorization: each `g` is uniquely `a₁ ⋯ aₙ` with
  `aᵢ` in factor `i`) → the map `(x : ∀ i, simplex (a i) (s i)) ↦ ∏ i, x i` is `Bijective`.
* "at least one of the factors is a subgroup" → `∃ i, ∃ H : Subgroup G, (H : Set G) = simplex (a i) (s i)`.
-/
def Statement : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (n : ℕ) (a : Fin n → G) (s : Fin n → ℕ),
    0 < n →
    (∀ i, 1 ≤ s i) →
    Function.Bijective (fun x : (i : Fin n) → simplex (a i) (s i) => ∏ i, (x i : G)) →
    ∃ i, ∃ H : Subgroup G, (H : Set G) = simplex (a i) (s i)

/-! ## Sanity: the hypotheses can all hold at once -/

/-- Trivial group, one factor `{e}`. -/
example : ∃ (n : ℕ) (a : Fin n → Unit) (s : Fin n → ℕ), 0 < n ∧ (∀ i, 1 ≤ s i) ∧
    Function.Bijective (fun x : (i : Fin n) → simplex (a i) (s i) => ∏ i, (x i : Unit)) := by
  refine ⟨1, fun _ => 1, fun _ => 1, Nat.one_pos, fun _ => le_rfl, ?_, ?_⟩
  · intro x y _
    funext i
    apply Subtype.ext
    rfl
  · intro y
    exact ⟨fun _ => ⟨1, 0, Nat.one_pos, rfl⟩, rfl⟩

/-- A nontrivial instance: `ℤ/4` (multiplicatively) = `{e, g} · {e, g²}` with `g` a generator,
two factors, neither forced to be the whole group. -/
example : ∃ (n : ℕ) (a : Fin n → Multiplicative (ZMod 4)) (s : Fin n → ℕ), 0 < n ∧
    (∀ i, 1 ≤ s i) ∧
    Function.Bijective
      (fun x : (i : Fin n) → simplex (a i) (s i) => ∏ i, (x i : Multiplicative (ZMod 4))) := by
  refine ⟨2, ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 2], fun _ => 2, by norm_num,
    fun _ => by norm_num, ?_⟩
  -- exponent vectors `k : Fin 2 → Fin 2` determine everything; the finite checks are by `decide`
  have hinj : ∀ k l : Fin 2 → Fin 2,
      ∏ i, (![Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd 2] i) ^ (k i : ℕ) =
        ∏ i, (![Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd 2] i) ^ (l i : ℕ) →
      k = l := by decide
  have hsurj : ∀ g : Multiplicative (ZMod 4), ∃ k : Fin 2 → Fin 2,
      ∏ i, (![Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd 2] i) ^ (k i : ℕ) = g := by
    decide
  constructor
  · intro x y h
    choose kx hkx ex using fun i => (x i).2
    choose ky hky ey using fun i => (y i).2
    have := hinj (fun i => ⟨kx i, hkx i⟩) (fun i => ⟨ky i, hky i⟩) (by simpa [ex, ey] using h)
    funext i
    apply Subtype.ext
    rw [← ex i, ← ey i]
    exact congrArg (fun k : Fin 2 → Fin 2 => _ ^ (k i : ℕ)) this
  · intro g
    obtain ⟨k, hk⟩ := hsurj g
    exact ⟨fun i => ⟨_, k i, (k i).2, rfl⟩, hk⟩

end TuriMath.HajosTheorem.A
