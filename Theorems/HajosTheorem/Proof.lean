import Theorems.HajosTheorem.A
import Theorems.HajosTheorem.Main

/-!
# Hajós's theorem: proof (Euler)

Proof of statement A, following G. Hajós, *Über einfache und mehrfache Bedeckung des
n-dimensionalen Raumes mit einem Würfelgitter*, Math. Z. 47 (1942), §§5, 9–12.

* Degenerate factors are handled first. If a factor repeats a power, or `a^s = 1`, it is
  `⟨a⟩`.
* Otherwise the factorization gives `∏ (1 + aᵢ + ⋯ + aᵢ^(sᵢ-1)) = Σ[G]` in `ℤ[G]`.
* Each series is split into prime series along the prime factorization of `sᵢ`.
* Hajós's Satz 33 (`Aux.main_ps`) gives a cyclic prime series, hence a cyclic factor.
-/

namespace TuriMath.HajosTheorem
open MonoidAlgebra Finset Aux
open scoped Classical

section Glue
variable {G : Type} [CommGroup G] [Fintype G]

/-- `[a]_{pq} = [a]_p · [a^p]_q`. -/
theorem ser_mul (A : G) (p q : ℕ) : ser A (p * q) = ser A p * ser (A ^ p) q := by
  induction q with
  | zero => simp [ser]
  | succ q ih =>
    rw [Nat.mul_succ, ser, Finset.sum_range_add, ← ser, ih, ser, ser, ser,
      Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← og_pow A p, ← pow_mul, ← pow_add, add_comm]

/-- Split a series along a list of lengths. -/
def splitS (A : G) : List ℕ → List (G × ℕ)
  | [] => []
  | p :: ps => (A, p) :: splitS (A ^ p) ps

theorem ser_splitS (A : G) (ps : List ℕ) :
    ser A ps.prod = ((splitS A ps).map fun t => ser t.1 t.2).prod := by
  induction ps generalizing A with
  | nil => simp [splitS, ser, MonoidAlgebra.one_def]
  | cons p ps ih => rw [List.prod_cons, ser_mul, ih]; simp [splitS]

theorem splitS_prime (A : G) (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime) :
    ∀ t ∈ splitS A ps, t.2.Prime := by
  induction ps generalizing A with
  | nil => simp [splitS]
  | cons p ps ih =>
    intro t ht
    simp only [splitS, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h p (by simp)
    · exact ih (A ^ p) (fun q hq => h q (by simp [hq])) t ht

theorem splitS_cyclic (A : G) (ps : List ℕ) :
    ∀ t ∈ splitS A ps, t.1 ^ t.2 = 1 → A ^ ps.prod = 1 := by
  induction ps generalizing A with
  | nil => simp [splitS]
  | cons p ps ih =>
    intro t ht h1
    simp only [splitS, List.mem_cons] at ht
    rw [List.prod_cons, pow_mul]
    rcases ht with rfl | ht
    · rw [h1, one_pow]
    · exact ih (A ^ p) t ht h1

theorem splitS_ne_nil (A : G) {ps : List ℕ} (h : ps ≠ []) : splitS A ps ≠ [] := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps => simp [splitS]

/-- If `a^t = 1` for some `1 ≤ t ≤ s`, the simplex is the subgroup `⟨a⟩`. -/
theorem simplex_eq_zpowers {a : G} {s t : ℕ} (ht : 0 < t) (hts : t ≤ s) (h : a ^ t = 1) :
    A.simplex a s = (Subgroup.zpowers a : Set G) := by
  ext x
  constructor
  · rintro ⟨k, -, rfl⟩; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a) k
  · intro hx
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf] at hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨k, ?_, rfl⟩
    have := orderOf_le_of_pow_eq_one ht h
    rw [Finset.mem_range] at hk; omega

end Glue

theorem hsub_sig {G : Type} [CommGroup G] [Fintype G] (K : Subgroup G) : hsub (sig K) = K := by
  apply le_antisymm
  · apply hsub_le_of; intro g hg; rw [coeff_sig] at hg
    split_ifs at hg with h
    · exact h
    · exact absurd rfl hg
  · intro g hg; apply mem_hsub; rw [coeff_sig, if_pos hg]; exact one_ne_zero

/-- **Hajós's theorem.** -/
theorem main : A.Statement := by
  intro G _ _ n a s hn hs hbij
  have : Fintype G := Fintype.ofFinite G
  -- a factor of length one is the trivial subgroup
  by_cases h1 : ∃ i, s i = 1
  · obtain ⟨i, hi⟩ := h1
    refine ⟨i, ⊥, ?_⟩
    ext x; simp [A.simplex, hi, eq_comm]
  push Not at h1
  have hs2 : ∀ i, 2 ≤ s i := fun i => by have := hs i; have := h1 i; omega
  -- a factor with a repeated power, or with `a^s = 1`, is `⟨a⟩`
  by_cases hdeg : ∃ i, ∃ t, 0 < t ∧ t ≤ s i ∧ a i ^ t = 1
  · obtain ⟨i, t, ht, hts, h⟩ := hdeg
    exact ⟨i, Subgroup.zpowers (a i), (simplex_eq_zpowers ht hts h).symm⟩
  exfalso
  push Not at hdeg
  have hinj : ∀ i, ∀ j < s i, ∀ k < s i, a i ^ j = a i ^ k → j = k := by
    intro i j hj k hk h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hjk | hjk
    · apply hdeg i (k - j) (by omega) (by omega)
      rw [← mul_left_cancel_iff (a := a i ^ j), ← pow_add, Nat.add_sub_cancel' hjk.le, mul_one, h]
    · apply hdeg i (j - k) (by omega) (by omega)
      rw [← mul_left_cancel_iff (a := a i ^ k), ← pow_add, Nat.add_sub_cancel' hjk.le, mul_one, h]
  -- the factorization in the group ring
  have hprod : ∏ i, ser (a i) (s i) = sig (⊤ : Subgroup G) := by
    simp only [ser]
    rw [Finset.prod_univ_sum]
    simp only [og_pow, ← map_prod]
    rw [sig, Finset.filter_true_of_mem (fun g _ => Subgroup.mem_top g)]
    apply Finset.sum_bij (fun f _ => ∏ i, a i ^ f i)
    · intro f _; exact Finset.mem_univ _
    · intro f hf f' hf' h
      rw [Fintype.mem_piFinset] at hf hf'
      have hx := hbij.1 (a₁ := fun i => ⟨a i ^ f i, f i, Finset.mem_range.1 (hf i), rfl⟩)
        (a₂ := fun i => ⟨a i ^ f' i, f' i, Finset.mem_range.1 (hf' i), rfl⟩) h
      funext i
      have := congrArg (fun x => (x i : G)) hx
      exact hinj i _ (Finset.mem_range.1 (hf i)) _ (Finset.mem_range.1 (hf' i)) this
    · intro g _
      obtain ⟨x, hx⟩ := hbij.2 g
      choose k hk hxk using fun i => (x i).2
      refine ⟨k, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (hk i), ?_⟩
      rw [← hx]; simp only [hxk]
    · intro f _; rfl
  -- split into prime series
  let S : Multiset (G × ℕ) :=
    (Finset.univ : Finset (Fin n)).val.bind fun i => (splitS (a i) (Nat.primeFactorsList (s i)) : Multiset (G × ℕ))
  have hPS : PS S = sig (⊤ : Subgroup G) := by
    rw [← hprod, PS, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    rw [Multiset.map_coe, Multiset.prod_coe, ← ser_splitS,
      Nat.prod_primeFactorsList (by have := hs2 i; omega)]
  have hprime : ∀ t ∈ S, t.2.Prime := by
    intro t ht
    obtain ⟨i, -, hti⟩ := Multiset.mem_bind.1 ht
    exact splitS_prime _ _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp) t hti
  have hSpos : 0 < Multiset.card S := by
    have hne := splitS_ne_nil (a ⟨0, hn⟩) (ps := Nat.primeFactorsList (s ⟨0, hn⟩)) (by
      rw [Ne, Nat.primeFactorsList_eq_nil]; have := hs2 ⟨0, hn⟩; omega)
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    exact Multiset.card_pos_iff_exists_mem.2
      ⟨t, Multiset.mem_bind.2 ⟨⟨0, hn⟩, (Finset.mem_univ _ : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n))), by simpa using ht⟩⟩
  obtain ⟨t, ht, hcyc⟩ := main_ps _ S rfl hSpos hprime (by rw [hPS, hsub_sig])
  obtain ⟨i, -, hti⟩ := Multiset.mem_bind.1 ht
  have := splitS_cyclic (a i) _ t hti hcyc
  rw [Nat.prod_primeFactorsList (by have := hs2 i; omega)] at this
  exact hdeg i (s i) (by have := hs2 i; omega) le_rfl this

end TuriMath.HajosTheorem
