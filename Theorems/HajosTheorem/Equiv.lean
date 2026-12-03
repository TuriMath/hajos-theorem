import Theorems.HajosTheorem.A
import Theorems.HajosTheorem.B

/-!
# Hajós's theorem: A ↔ B (Euler)

Matching of the two statements: `Finite` vs `Fintype`; `Bijective` of the product map on the
subtype-pi vs `∃!` of a function into `G` with membership conditions; `∃ H : Subgroup, ↑H = S`
vs the written-out subgroup axioms. Neither statement is proved here; each direction uses the other.
-/

namespace TuriMath.HajosTheorem

theorem simplex_eq {G : Type} [Monoid G] (a : G) (s : ℕ) :
    A.simplex a s = B.simplex a s := by
  ext x
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩

theorem fact_iff_bij {G : Type} [CommGroup G] {n : ℕ} (S : Fin n → Set G) :
    Function.Bijective (fun x : (i : Fin n) → S i => ∏ i, (x i : G)) ↔
      B.IsFactorization S := by
  constructor
  · rintro ⟨hinj, hsurj⟩ g
    obtain ⟨x, hx⟩ := hsurj g
    refine ⟨fun i => (x i : G), ⟨fun i => (x i).2, hx⟩, ?_⟩
    rintro f ⟨hf, hfg⟩
    have := @hinj (fun i => ⟨f i, hf i⟩) x (by simpa [hx] using hfg)
    funext i
    exact congrArg (fun y : (i : Fin n) → S i => (y i : G)) this
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨f, _, hu⟩ := h (∏ i, (y i : G))
      have h1 := hu (fun i => (x i : G)) ⟨fun i => (x i).2, hxy⟩
      have h2 := hu (fun i => (y i : G)) ⟨fun i => (y i).2, rfl⟩
      funext i
      exact Subtype.ext (congrFun (h1.trans h2.symm) i)
    · intro g
      obtain ⟨f, ⟨hf, hfg⟩, _⟩ := h g
      exact ⟨fun i => ⟨f i, hf i⟩, hfg⟩

theorem subgroup_iff {G : Type} [CommGroup G] (S : Set G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔ B.IsSubgroupSet S := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.one_mem, fun x hx y hy => H.mul_mem hx hy, fun x hx => H.inv_mem hx⟩
  · rintro ⟨h1, hm, hi⟩
    exact ⟨{ carrier := S, one_mem' := h1, mul_mem' := fun hx hy => hm _ hx _ hy,
             inv_mem' := fun hx => hi _ hx }, rfl⟩

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA G _ _ n a s hn hs hf
    have : Finite G := Finite.of_fintype G
    have hbij : Function.Bijective
        (fun x : (i : Fin n) → A.simplex (a i) (s i) => ∏ i, (x i : G)) := by
      refine (fact_iff_bij (fun i => A.simplex (a i) (s i))).2 ?_
      have e : (fun i => A.simplex (a i) (s i)) = fun i => B.simplex (a i) (s i) :=
        funext fun i => simplex_eq _ _
      rw [e]; exact hf
    obtain ⟨i, H, hH⟩ := hA G n a s hn hs hbij
    exact ⟨i, by rw [← simplex_eq]; exact (subgroup_iff _).1 ⟨H, hH⟩⟩
  · intro hB G _ _ n a s hn hs hbij
    have : Fintype G := Fintype.ofFinite G
    have hf : B.IsFactorization (fun i => B.simplex (a i) (s i)) := by
      have e : (fun i => A.simplex (a i) (s i)) = fun i => B.simplex (a i) (s i) :=
        funext fun i => simplex_eq _ _
      rw [← e]; exact (fact_iff_bij _).1 hbij
    obtain ⟨i, hi⟩ := hB G n a s hn hs hf
    refine ⟨i, ?_⟩
    rw [simplex_eq]; exact (subgroup_iff _).2 hi

end TuriMath.HajosTheorem
