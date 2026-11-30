import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1
import Mathlib

/-!
# Reduction `R1.H2.R1` of Markel's general `S₃`-conjecture

Target: `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1.H2`, the general Markel (1973)
conjecture that every nontrivial finite group whose conjugacy classes have pairwise distinct sizes
(an *ah-group*) is isomorphic to `S₃`.

Everything classification-free is proved here inside the Lean 4 kernel:
1. Rationality (`isConj_pow_of_coprime`), reality (`isConj_inv`), trivial centre, and Burnside's
   even-order theorem (`two_dvd_card_of_all_real`) for arbitrary ah-groups, enabling strong
   induction on `|G|` without carrying auxiliary hypotheses.
2. The unweighted and quotient capacity principles (`card_div_card_le_sum`,
   `card_quotient_div_le_sum`) and the filtered tilted / real-power quotient centraliser moment
   inequalities (`weighted_quotient_capacity`, `quotient_rpow_moment_le`).
3. Exact `{2,3,5}` and `{2,3,5,7}` smooth divisor reciprocal bounds (`< 15/4`, `< 35/8`),
   order-filtered tail bounds, the `{2,3,5,7}` tail `< 325/336` above `24`, the minimum-centraliser
   theorem `exists_card_centralizer_le_twenty_four` (`c_min ≤ 24`), the wreath cycle bound
   `four_mul_sum_le_outer_mul_prod` (`4 K ≤ C`), and smoothness of the joint conjugation kernel on
   centreless `p`-chief sections (`not_prime_dvd_card_of_le_sectionCentralizer`).
4. General cyclic Hall centraliser complement descent (`exists_ah_complement_in_centralizer`,
   `centralizer_hall_index_eq_one_or_six`), existence of the solvable radical
   (`exists_normal_solvable_radical`), a direct proof that no prime `p ≥ 5` with `¬ p² ∣ |G|`
   divides ANY normal solvable subgroup of `G` (`not_prime_dvd_card_solvable_normal_of_not_sq_dvd`),
   and the coprime-lifting-free `R1` socle reductions (`false_of_prime_not_dvd_card_power_normal`
   and `centralizer_eq_bot_of_prime_exact_dvd`).

The strong induction in `main` splits any minimal counterexample `G` by the largest prime `p`
dividing `|G|` into four disjoint hypotheses `H1..H4`:
* `H1` : Zhou–Gorshkov `{2,3,5}` theorem (`|G| = 2ᵃ 3ᵇ 5ᶜ ⇒ G ≃* S₃`).
* `H2` : Single-prime radical-quotient exclusion (`p ≥ 7`, `p ∥ |G|`, with `R = Rad(G)` satisfying
  `p ∤ |R|` and `|C_{G/R}(y)| ≤ 6 p` supplied by `main`).
* `H3` : Repeated largest prime cutoff (`p² ∣ |G| ⇒ p ≤ 7` in a minimal counterexample).
* `H4` : Repeated-`7` four-prime exclusion (`|G| = 2ᵃ 3ᵇ 5ᶜ 7ᵈ`, `49 ∣ |G|`, against `c_min ≤ 24`
  supplied by `main`).
-/

-- Credit: @CameronTofer (agents: m1-carbon, codex, claude-code, claude-ideas)

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

open ConjugacyClassSizes Finset
open scoped commutatorElement

section BasicAhStructure

variable {G : Type*} [Group G]

/-- Orbit–stabiliser for conjugacy classes: `|g^G| · |C_G(g)| = |G|`. -/
theorem conjClassCard_mk_mul_card_centralizer (g : G) :
    conjClassCard (ConjClasses.mk g) * Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Nat.card G := by
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    ← ConjAct.orbit_eq_carrier_conjClasses,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.card_congr ConjAct.toConjAct.symm.toEquiv

/-- In an ah-group, elements with equal centraliser orders are conjugate. -/
theorem isConj_of_card_centralizer_eq [Fintype G] (h : HasDistinctConjClassSizes G) {x y : G}
    (hxy : Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card (Subgroup.centralizer ({y} : Set G))) : IsConj x y := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  apply h
  have hx := conjClassCard_mk_mul_card_centralizer x
  have hy := conjClassCard_mk_mul_card_centralizer y
  have hpos : 0 < Nat.card (Subgroup.centralizer ({y} : Set G)) := Nat.card_pos
  rw [hxy] at hx
  exact Nat.eq_of_mul_eq_mul_right hpos (hx.trans hy.symm)

theorem centralizer_singleton_eq_of_zpowers_eq {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) :
    Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer {y} := by
  rw [← Subgroup.centralizer_closure {x}, ← Subgroup.centralizer_closure {y},
    ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure, hxy]

theorem isConj_of_zpowers_eq [Fintype G] (h : HasDistinctConjClassSizes G) {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) : IsConj x y :=
  isConj_of_card_centralizer_eq h (by rw [centralizer_singleton_eq_of_zpowers_eq hxy])

/-- Every element of an ah-group is conjugate to its inverse. -/
theorem isConj_inv [Fintype G] (h : HasDistinctConjClassSizes G) (x : G) : IsConj x x⁻¹ :=
  isConj_of_zpowers_eq h Subgroup.zpowers_inv.symm

/-- Rationality: every element of an ah-group is conjugate to `x ^ k` for `k` coprime to `orderOf x`. -/
theorem isConj_pow_of_coprime [Fintype G] (h : HasDistinctConjClassSizes G) (x : G) {k : ℕ}
    (hk : k.Coprime (orderOf x)) : IsConj x (x ^ k) := by
  apply isConj_of_zpowers_eq h
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hk
    rw [Subgroup.zpowers_le]
    have hmem := Subgroup.npow_mem_zpowers (x ^ k) m
    rwa [hm] at hmem
  · rw [Subgroup.zpowers_le]
    exact Subgroup.npow_mem_zpowers x k

/-- Quotient centraliser bound: `|C_{G/N}(gN)| ≤ |C_G(g)|` for any normal subgroup `N` and `g : G`. -/
theorem card_centralizer_quotient_le [Fintype G] (N : Subgroup G) [N.Normal] (g : G) :
    Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N g} : Set (G ⧸ N))) ≤
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  classical
  let q : G ⧸ N := QuotientGroup.mk' N g
  let S : Set G := QuotientGroup.mk' N ⁻¹' (ConjClasses.mk q).carrier
  have hsub : (ConjClasses.mk g).carrier ⊆ S := by
    intro x hx
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx
    obtain ⟨c, hc⟩ := isConj_iff.mp hx
    simp only [S, Set.mem_preimage, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨QuotientGroup.mk' N c, by rw [← map_inv, ← map_mul, ← map_mul, hc]⟩
  have hle_S : Nat.card (ConjClasses.mk g).carrier ≤ Nat.card S := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcardS : Nat.card S = Nat.card N * conjClassCard (ConjClasses.mk q) := by
    simpa [S, QuotientGroup.mk'_apply, conjClassCard] using
      QuotientGroup.card_preimage_mk N (ConjClasses.mk q).carrier
  have hcardG : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hg := conjClassCard_mk_mul_card_centralizer g
  have hq := conjClassCard_mk_mul_card_centralizer q
  have hmul_le : conjClassCard (ConjClasses.mk g) * Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N))) ≤
      conjClassCard (ConjClasses.mk q) * Nat.card N *
        Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N))) := by
    have h1 : conjClassCard (ConjClasses.mk g) ≤ conjClassCard (ConjClasses.mk q) * Nat.card N := by
      rw [mul_comm, ← hcardS]; exact hle_S
    exact Nat.mul_le_mul_right _ h1
  have hrhs : conjClassCard (ConjClasses.mk q) * Nat.card N *
      Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N))) =
      conjClassCard (ConjClasses.mk g) * Nat.card (Subgroup.centralizer ({g} : Set G)) := by
    calc conjClassCard (ConjClasses.mk q) * Nat.card N *
          Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N)))
        = (conjClassCard (ConjClasses.mk q) *
            Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N)))) * Nat.card N := by ring
      _ = Nat.card (G ⧸ N) * Nat.card N := by rw [hq]
      _ = Nat.card G := hcardG.symm
      _ = conjClassCard (ConjClasses.mk g) * Nat.card (Subgroup.centralizer ({g} : Set G)) := hg.symm
  rw [hrhs] at hmul_le
  have hgpos : 0 < conjClassCard (ConjClasses.mk g) := by
    have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, IsConj.refl _⟩⟩
    exact Nat.card_pos
  exact Nat.le_of_mul_le_mul_left hmul_le hgpos

/-- Burnside's parity lemma: every nontrivial finite group in which each element is conjugate to its
inverse has even order. -/
theorem even_card_of_hasDistinctConjClassSizes [Fintype G] [Nontrivial G]
    (h : HasDistinctConjClassSizes G) : Even (Nat.card G) := by
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
  have hpow : ∀ x : G, x ^ (2 * k + 1) = 1 := fun x => by
    rw [← hk]; exact pow_card_eq_one'
  have hall : ∀ x : G, x = 1 := by
    intro x
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_inv h x)
    have hc2 : c ^ 2 * x = x * c ^ 2 := by
      have e : c ^ 2 * x * (c ^ 2)⁻¹ = x := by
        have e1 : c ^ 2 * x * (c ^ 2)⁻¹ = c * (c * x * c⁻¹) * c⁻¹ := by rw [pow_two]; group
        have e2 : c * (c * x * c⁻¹) * c⁻¹ = c * x⁻¹ * c⁻¹ := by rw [hc]
        have e3 : c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
        rw [e1, e2, e3, hc, inv_inv]
      exact mul_inv_eq_iff_eq_mul.mp e
    have hcpow : (c ^ 2) ^ (k + 1) = c := by
      calc (c ^ 2) ^ (k + 1) = c ^ (1 + (2 * k + 1)) := by rw [← pow_mul]; congr 1; ring
        _ = c := by rw [pow_add, hpow c, mul_one, pow_one]
    have hcomm : Commute c x := by
      have h3 : Commute ((c ^ 2) ^ (k + 1)) x := (show Commute (c ^ 2) x from hc2).pow_left (k + 1)
      rwa [hcpow] at h3
    have hxinv : x = x⁻¹ := by rwa [hcomm.eq, mul_inv_cancel_right] at hc
    have hx2 : x ^ 2 = 1 := by calc
      x ^ 2 = x * x⁻¹ := by rw [pow_two, ← hxinv]
      _ = 1 := mul_inv_cancel x
    calc x = x ^ (2 * k + 1) * x := by rw [hpow x, one_mul]
      _ = x ^ (2 * (k + 1)) := by rw [← pow_succ]; congr 1
      _ = (x ^ 2) ^ (k + 1) := pow_mul x 2 (k + 1)
      _ = 1 := by rw [hx2, one_pow]
  obtain ⟨y, hy⟩ := exists_ne (1 : G)
  exact hy (hall y)

end BasicAhStructure

section CapacityAndMoments

variable {G : Type*} [Group G] [Fintype G]

theorem sum_conjClassCard_eq_card_preimage (s : Finset (ConjClasses G)) :
    ∑ c ∈ s, conjClassCard c = Nat.card (ConjClasses.mk ⁻¹' (s : Set (ConjClasses G))) := by
  classical
  calc
    _ = ∑ c ∈ s, Nat.card {a : G // ConjClasses.mk a = c} := by
      simp only [conjClassCard, ConjClasses.carrier_eq_preimage_mk]
      rfl
    _ = _ := (Finset.card_preimage_eq_sum_card_image_eq (fun _ _ => Set.toFinite _)).symm

/-- **Unweighted subset capacity principle.** -/
theorem card_div_card_le_sum (h : HasDistinctConjClassSizes G) (S : Set G)
    (hS : ∀ g x : G, g ∈ S → x * g * x⁻¹ ∈ S) (A : Finset ℕ)
    (hA : ∀ g ∈ S, Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ A) :
    (Nat.card S : ℚ) / Nat.card G ≤ ∑ d ∈ A, (1 : ℚ) / d := by
  classical
  let κ (c : ConjClasses G) := Nat.card G / conjClassCard c
  have hk (x : G) : κ (ConjClasses.mk x) = Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    have : Nonempty (ConjClasses.mk x).carrier := ⟨⟨x, IsConj.refl _⟩⟩
    apply Nat.div_eq_of_eq_mul_right (Nat.card_pos (α := (ConjClasses.mk x).carrier))
    exact (conjClassCard_mk_mul_card_centralizer x).symm
  have ki : Function.Injective κ := by
    intro c c' e
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective c'
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_of_card_centralizer_eq h
      ((hk x).symm.trans (e.trans (hk y))))
  let T : Finset (ConjClasses G) := Finset.univ.filter (fun c => ∃ g ∈ S, ConjClasses.mk g = c)
  have hpre : ConjClasses.mk ⁻¹' (T : Set (ConjClasses G)) = S := by
    ext y
    simp only [Set.mem_preimage, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, hgy⟩
      obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgy)
      rw [← hx]
      exact hS g x hg
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hcard : (Nat.card S : ℚ) = ∑ c ∈ T, (conjClassCard c : ℚ) := by
    rw [← hpre, ← sum_conjClassCard_eq_card_preimage T, Nat.cast_sum]
  have hGpos : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hterm : ∀ c ∈ T, (conjClassCard c : ℚ) / Nat.card G = (1 : ℚ) / κ c := by
    intro c _
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rw [hk x]
    have hm := conjClassCard_mk_mul_card_centralizer x
    have hcpos : (0 : ℚ) < Nat.card (Subgroup.centralizer ({x} : Set G)) := by
      exact_mod_cast Nat.card_pos
    have hm' : (conjClassCard (ConjClasses.mk x) : ℚ) *
        Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G := by exact_mod_cast hm
    rw [div_eq_div_iff hGpos.ne' hcpos.ne', one_mul]
    exact hm'
  have hsub : T.image κ ⊆ A := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hc).2
    rw [hk g]
    exact hA g hg
  calc (Nat.card S : ℚ) / Nat.card G = ∑ c ∈ T, (conjClassCard c : ℚ) / Nat.card G := by
        rw [hcard, Finset.sum_div]
    _ = ∑ c ∈ T, (1 : ℚ) / κ c := Finset.sum_congr rfl hterm
    _ = ∑ d ∈ T.image κ, (1 : ℚ) / d :=
        (Finset.sum_image (f := fun d : ℕ => (1 : ℚ) / d) ki.injOn).symm
    _ ≤ ∑ d ∈ A, (1 : ℚ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- **Quotient fibre capacity principle.** -/
theorem card_quotient_div_le_sum (h : HasDistinctConjClassSizes G) (N : Subgroup G) [N.Normal]
    (X : Set (G ⧸ N)) (hX : ∀ q y : G ⧸ N, q ∈ X → y * q * y⁻¹ ∈ X) (A : Finset ℕ)
    (hA : ∀ g : G, QuotientGroup.mk' N g ∈ X →
      Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ A) :
    (Nat.card X : ℚ) / Nat.card (G ⧸ N) ≤ ∑ d ∈ A, (1 : ℚ) / d := by
  classical
  let S : Set G := QuotientGroup.mk ⁻¹' X
  have hS : ∀ g x : G, g ∈ S → x * g * x⁻¹ ∈ S := by
    intro g x hg
    change QuotientGroup.mk' N (x * g * x⁻¹) ∈ X
    rw [map_mul, map_mul, map_inv]
    exact hX _ _ hg
  have key := card_div_card_le_sum h S hS A (fun g hg => hA g hg)
  have hcardS : Nat.card S = Nat.card N * Nat.card X := QuotientGroup.card_preimage_mk N X
  have hcardG : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hNpos : (0 : ℚ) < Nat.card N := by exact_mod_cast Nat.card_pos
  have hQpos : (0 : ℚ) < Nat.card (G ⧸ N) := by exact_mod_cast Nat.card_pos
  have heq : (Nat.card S : ℚ) / Nat.card G = (Nat.card X : ℚ) / Nat.card (G ⧸ N) := by
    rw [hcardS, hcardG]
    push_cast
    field_simp
  rw [← heq]
  exact key

private theorem sum_increments_inline (W : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), if i = 0 then W 0 else W i - W (i - 1)) = W k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp

private theorem expand_weight_inline (W : ℕ → ℝ) (c b : ℕ) (h : c ≤ b) :
    (∑ i ∈ Finset.range (b + 1),
      if i ≤ c then (if i = 0 then W 0 else W i - W (i - 1)) else 0) = W c := by
  classical
  rw [← Finset.sum_filter]
  have heq : (Finset.range (b + 1)).filter (fun i => i ≤ c) = Finset.range (c + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [heq, sum_increments_inline]

private theorem sum_by_tails_inline {α : Type*} (s : Finset α) (c : α → ℕ) (mass : α → ℝ)
    (W : ℕ → ℝ) (b : ℕ) (hb : ∀ x ∈ s, c x ≤ b) :
    (∑ x ∈ s, W (c x) * mass x) =
      ∑ i ∈ Finset.range (b + 1),
        (if i = 0 then W 0 else W i - W (i - 1)) *
          ∑ x ∈ s, if i ≤ c x then mass x else 0 := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ i ∈ Finset.range (b + 1),
          if i ≤ c x then (if i = 0 then W 0 else W i - W (i - 1)) * mass x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← expand_weight_inline W (c x) b (hb x hx), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp

/-- Finite tail domination implies domination for every nonnegative monotone weight. -/
theorem weighted_le_of_tail_le {α β : Type*} (s : Finset α) (t : Finset β)
    (c : α → ℕ) (d : β → ℕ) (mass : α → ℝ) (cap : β → ℝ)
    (W : ℕ → ℝ) (hW₀ : 0 ≤ W 0) (hW : Monotone W)
    (htail : ∀ i : ℕ, (∑ x ∈ s, if i ≤ c x then mass x else 0) ≤
                        ∑ y ∈ t, if i ≤ d y then cap y else 0) :
    (∑ x ∈ s, W (c x) * mass x) ≤ ∑ y ∈ t, W (d y) * cap y := by
  classical
  let b := max (s.sup c) (t.sup d)
  rw [sum_by_tails_inline s c mass W b (fun _ hx => (Finset.le_sup hx).trans (le_max_left _ _)),
      sum_by_tails_inline t d cap W b (fun _ hy => (Finset.le_sup hy).trans (le_max_right _ _))]
  apply Finset.sum_le_sum
  intro i _
  have hΔ : 0 ≤ (if i = 0 then W 0 else W i - W (i - 1)) := by
    cases i with
    | zero => simpa using hW₀
    | succ n => simpa using sub_nonneg.mpr (hW (Nat.le_succ n))
  exact mul_le_mul_of_nonneg_left (htail i) hΔ

private theorem centralizer_card_conjugate {H : Type*} [Group H] [Fintype H] (g x : H) :
    Nat.card (Subgroup.centralizer ({x * g * x⁻¹} : Set H)) =
      Nat.card (Subgroup.centralizer ({g} : Set H)) := by
  have hc : ConjClasses.mk g = ConjClasses.mk (x * g * x⁻¹) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, rfl⟩)
  have hp : 0 < conjClassCard (ConjClasses.mk g) := by
    have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, IsConj.refl _⟩⟩
    exact Nat.card_pos
  have he := conjClassCard_mk_mul_card_centralizer (x * g * x⁻¹)
  rw [← hc] at he
  exact Nat.eq_of_mul_eq_mul_left hp (he.trans (conjClassCard_mk_mul_card_centralizer g).symm)

/-- **Filtered tilted quotient capacity.** -/
theorem weighted_quotient_capacity
    (h : HasDistinctConjClassSizes G) (N : Subgroup G) [N.Normal]
    (X : Set (G ⧸ N)) (hX : ∀ q y : G ⧸ N, q ∈ X → y * q * y⁻¹ ∈ X) (A : Finset ℕ)
    (hA : ∀ g : G, QuotientGroup.mk' N g ∈ X →
      Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ A)
    (W : ℕ → ℝ) (hW₀ : 0 ≤ W 0) (hW : Monotone W) :
    (∑ q ∈ X.toFinite.toFinset, W (Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N))))) /
      Nat.card (G ⧸ N) ≤ ∑ d ∈ A, W d / d := by
  classical
  let c (q : G ⧸ N) := Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N)))
  rw [Finset.sum_div]
  simp only [div_eq_mul_inv]
  apply weighted_le_of_tail_le X.toFinite.toFinset A c id
    (fun _ => (Nat.card (G ⧸ N) : ℝ)⁻¹) (fun d => (d : ℝ)⁻¹) W hW₀ hW
  intro i
  let Y : Set (G ⧸ N) := {q | q ∈ X ∧ i ≤ c q}
  have hy : ∀ q y : G ⧸ N, q ∈ Y → y * q * y⁻¹ ∈ Y := by
    rintro q y ⟨hq, hi⟩
    exact ⟨hX q y hq, hi.trans_eq (centralizer_card_conjugate q y).symm⟩
  let B := A.filter (fun d => i ≤ d)
  have hb : ∀ g : G, QuotientGroup.mk' N g ∈ Y →
      Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ B := by
    rintro g ⟨hg, hi⟩
    exact Finset.mem_filter.mpr ⟨hA g hg, hi.trans (card_centralizer_quotient_le N g)⟩
  have hrat := card_quotient_div_le_sum h N Y hy B hb
  have hreal : (Nat.card Y : ℝ) / Nat.card (G ⧸ N) ≤ ∑ d ∈ B, (1 : ℝ) / d := by
    have hc := (Rat.cast_le (K := ℝ)).2 hrat
    push_cast at hc
    exact hc
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hset : X.toFinite.toFinset.filter (fun q => i ≤ c q) = Y.toFinite.toFinset := by
    ext q; simp [Y]
  rw [hset, Finset.sum_const, nsmul_eq_mul]
  have hcard : Y.toFinite.toFinset.card = Nat.card Y := by
    rw [← Set.ncard_eq_toFinset_card]; rfl
  simpa only [B, id_eq, hcard, one_div, div_eq_mul_inv, one_mul] using hreal

/-- **Real-power centraliser moment inequality on a quotient.** -/
theorem quotient_rpow_moment_le
    (h : HasDistinctConjClassSizes G) (N : Subgroup G) [N.Normal]
    (X : Set (G ⧸ N)) (hX : ∀ q y : G ⧸ N, q ∈ X → y * q * y⁻¹ ∈ X) (A : Finset ℕ)
    (hA : ∀ g : G, QuotientGroup.mk' N g ∈ X →
      Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ A) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ q ∈ X.toFinite.toFinset, (Nat.card (Subgroup.centralizer ({q} : Set (G ⧸ N))) : ℝ) ^ δ) /
      Nat.card (G ⧸ N) ≤ ∑ d ∈ A, (d : ℝ) ^ δ / d := by
  apply weighted_quotient_capacity h N X hX A hA (fun n => (n : ℝ) ^ δ)
  · exact Real.rpow_nonneg (by positivity) _
  · intro a b hab
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) hδ

end CapacityAndMoments

section SmoothArithmeticAndMinCentralizer

private theorem smooth3_mul {m n : ℕ}
    (hm : 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 5)
    (hn : 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 5) :
    0 < m * n ∧ ∀ p : ℕ, p.Prime → p ∣ m * n → p ≤ 5 := by
  refine ⟨Nat.mul_pos hm.1 hn.1, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact hm.2 p hp h1
  · exact hn.2 p hp h2

private theorem smooth4_mul {m n : ℕ}
    (hm : 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 7)
    (hn : 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) :
    0 < m * n ∧ ∀ p : ℕ, p.Prime → p ∣ m * n → p ≤ 7 := by
  refine ⟨Nat.mul_pos hm.1 hn.1, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact hm.2 p hp h1
  · exact hn.2 p hp h2

theorem exists_pow_of_smooth_five :
    ∀ n : ℕ, (0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 5) →
      ∃ a b c : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, 0, 0, by simp [h1]⟩
    · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hkpos : 0 < k := Nat.pos_of_mul_pos_left hn.1
      have hlt : k < p * k := (Nat.lt_mul_iff_one_lt_left hkpos).mpr hp.one_lt
      obtain ⟨a, b, c, hk⟩ := ih k hlt
        ⟨hkpos, fun q hq hqk => hn.2 q hq (dvd_mul_of_dvd_right hqk p)⟩
      have hp5 : p ≤ 5 := hn.2 p hp (dvd_mul_right p k)
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact ⟨a + 1, b, c, by rw [hk]; ring⟩
      · exact ⟨a, b + 1, c, by rw [hk]; ring⟩
      · exact absurd hp (by decide)
      · exact ⟨a, b, c + 1, by rw [hk]; ring⟩

theorem exists_pow_of_smooth_seven :
    ∀ n : ℕ, (0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
      ∃ a b c d : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, 0, 0, 0, by simp [h1]⟩
    · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hkpos : 0 < k := Nat.pos_of_mul_pos_left hn.1
      have hlt : k < p * k := (Nat.lt_mul_iff_one_lt_left hkpos).mpr hp.one_lt
      obtain ⟨a, b, c, d, hk⟩ := ih k hlt
        ⟨hkpos, fun q hq hqk => hn.2 q hq (dvd_mul_of_dvd_right hqk p)⟩
      have hp7 : p ≤ 7 := hn.2 p hp (dvd_mul_right p k)
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact ⟨a + 1, b, c, d, by rw [hk]; ring⟩
      · exact ⟨a, b + 1, c, d, by rw [hk]; ring⟩
      · exact absurd hp (by decide)
      · exact ⟨a, b, c + 1, d, by rw [hk]; ring⟩
      · exact absurd hp (by decide)
      · exact ⟨a, b, c, d + 1, by rw [hk]; ring⟩

private theorem geom_two (A : ℕ) : ∑ i ∈ range (A + 1), 2 ^ i + 1 = 2 ^ (A + 1) := by
  induction A with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; omega

private theorem geom_three (B : ℕ) : 2 * ∑ i ∈ range (B + 1), 3 ^ i + 1 = 3 ^ (B + 1) := by
  induction B with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; omega

private theorem geom_five (C : ℕ) : 4 * ∑ i ∈ range (C + 1), 5 ^ i + 1 = 5 ^ (C + 1) := by
  induction C with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; omega

private theorem geom_seven (D : ℕ) : 6 * ∑ i ∈ range (D + 1), 7 ^ i + 1 = 7 ^ (D + 1) := by
  induction D with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; omega

theorem sigma_bound_three_primes (A B C : ℕ) :
    4 * ArithmeticFunction.sigma 1 (2 ^ A * 3 ^ B * 5 ^ C) < 15 * (2 ^ A * 3 ^ B * 5 ^ C) := by
  have h23 : (2 ^ A).Coprime (3 ^ B) := Nat.Coprime.pow _ _ (by norm_num)
  have h235 : (2 ^ A * 3 ^ B).Coprime (5 ^ C) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h235,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h23,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five]
  have e2 := geom_two A
  have e3 := geom_three B
  have e5 := geom_five C
  set s2 := ∑ i ∈ range (A + 1), 2 ^ i
  set s3 := ∑ i ∈ range (B + 1), 3 ^ i
  set s5 := ∑ i ∈ range (C + 1), 5 ^ i
  have f2 : s2 < 2 * 2 ^ A := by rw [pow_succ] at e2; omega
  have f3 : 2 * s3 < 3 * 3 ^ B := by rw [pow_succ] at e3; omega
  have f5 : 4 * s5 < 5 * 5 ^ C := by rw [pow_succ] at e5; omega
  have g1 : s2 * (2 * s3) < (2 * 2 ^ A) * (3 * 3 ^ B) := Nat.mul_lt_mul'' f2 f3
  have g2 : s2 * (2 * s3) * (4 * s5) < (2 * 2 ^ A) * (3 * 3 ^ B) * (5 * 5 ^ C) :=
    Nat.mul_lt_mul'' g1 f5
  nlinarith [g2]

theorem sigma_bound_four_primes (A B C D : ℕ) :
    8 * ArithmeticFunction.sigma 1 (2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D) <
      35 * (2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D) := by
  have h23 : (2 ^ A).Coprime (3 ^ B) := Nat.Coprime.pow _ _ (by norm_num)
  have h235 : (2 ^ A * 3 ^ B).Coprime (5 ^ C) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have h2357 : (2 ^ A * 3 ^ B * 5 ^ C).Coprime (7 ^ D) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num)))
      (Nat.Coprime.pow _ _ (by norm_num))
  have hp7 : Nat.Prime 7 := by norm_num
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2357,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h235,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h23,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five,
    ArithmeticFunction.sigma_one_apply_prime_pow hp7]
  have e2 := geom_two A
  have e3 := geom_three B
  have e5 := geom_five C
  have e7 := geom_seven D
  set s2 := ∑ i ∈ range (A + 1), 2 ^ i
  set s3 := ∑ i ∈ range (B + 1), 3 ^ i
  set s5 := ∑ i ∈ range (C + 1), 5 ^ i
  set s7 := ∑ i ∈ range (D + 1), 7 ^ i
  have f2 : s2 < 2 * 2 ^ A := by rw [pow_succ] at e2; omega
  have f3 : 2 * s3 < 3 * 3 ^ B := by rw [pow_succ] at e3; omega
  have f5 : 4 * s5 < 5 * 5 ^ C := by rw [pow_succ] at e5; omega
  have f7 : 6 * s7 < 7 * 7 ^ D := by rw [pow_succ] at e7; omega
  have g1 : s2 * (2 * s3) < (2 * 2 ^ A) * (3 * 3 ^ B) := Nat.mul_lt_mul'' f2 f3
  have g2 : s2 * (2 * s3) * (4 * s5) < (2 * 2 ^ A) * (3 * 3 ^ B) * (5 * 5 ^ C) :=
    Nat.mul_lt_mul'' g1 f5
  have g3 : s2 * (2 * s3) * (4 * s5) * (6 * s7) <
      (2 * 2 ^ A) * (3 * 3 ^ B) * (5 * 5 ^ C) * (7 * 7 ^ D) :=
    Nat.mul_lt_mul'' g2 f7
  nlinarith [g3]

theorem sum_inv_divisors (N : ℕ) (hN : N ≠ 0) :
    ∑ d ∈ N.divisors, (1 : ℚ) / d = (ArithmeticFunction.sigma 1 N : ℚ) / N := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← Nat.sum_div_divisors N (fun d => (d : ℚ)),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hd' hd0]
  field_simp

theorem sum_inv_threePrimeSmooth_lt (A : Finset ℕ)
    (hA : ∀ d ∈ A, 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 5) :
    ∑ d ∈ A, (1 : ℚ) / d < 15 / 4 := by
  have hprod : 0 < ∏ x ∈ A, x ∧ ∀ p : ℕ, p.Prime → p ∣ ∏ x ∈ A, x → p ≤ 5 := by
    classical
    induction A using Finset.induction_on with
    | empty => exact ⟨by norm_num, fun p hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact smooth3_mul (hA a (Finset.mem_insert_self a s))
        (ih (fun d hd => hA d (Finset.mem_insert_of_mem hd)))
  obtain ⟨a, b, c, hN⟩ := exists_pow_of_smooth_five _ hprod
  set N := 2 ^ a * 3 ^ b * 5 ^ c
  have hN0 : N ≠ 0 := by positivity
  have hsub : A ⊆ N.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨hN ▸ Finset.dvd_prod_of_mem _ hd, hN0⟩
  calc ∑ d ∈ A, (1 : ℚ) / d
      ≤ ∑ d ∈ N.divisors, (1 : ℚ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ < 15 / 4 := by
      rw [sum_inv_divisors N hN0, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h' : ((4 * ArithmeticFunction.sigma 1 N : ℕ) : ℚ) < ((15 * N : ℕ) : ℚ) := by
        exact_mod_cast sigma_bound_three_primes a b c
      push_cast at h'
      linarith

theorem sum_inv_fourPrimeSmooth_lt (A : Finset ℕ)
    (hA : ∀ d ∈ A, 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 7) :
    ∑ d ∈ A, (1 : ℚ) / d < 35 / 8 := by
  have hprod : 0 < ∏ x ∈ A, x ∧ ∀ p : ℕ, p.Prime → p ∣ ∏ x ∈ A, x → p ≤ 7 := by
    classical
    induction A using Finset.induction_on with
    | empty => exact ⟨by norm_num, fun p hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact smooth4_mul (hA a (Finset.mem_insert_self a s))
        (ih (fun d hd => hA d (Finset.mem_insert_of_mem hd)))
  obtain ⟨a, b, c, e, hN⟩ := exists_pow_of_smooth_seven _ hprod
  set N := 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e
  have hN0 : N ≠ 0 := by positivity
  have hsub : A ⊆ N.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨hN ▸ Finset.dvd_prod_of_mem _ hd, hN0⟩
  calc ∑ d ∈ A, (1 : ℚ) / d
      ≤ ∑ d ∈ N.divisors, (1 : ℚ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ < 35 / 8 := by
      rw [sum_inv_divisors N hN0, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h' : ((8 * ArithmeticFunction.sigma 1 N : ℕ) : ℚ) < ((35 * N : ℕ) : ℚ) := by
        exact_mod_cast sigma_bound_four_primes a b c e
      push_cast at h'
      linarith

theorem sum_inv_threePrimeSmooth_multiple_lt {m : ℕ} (hm : 0 < m) (A B : Finset ℕ)
    (hA : ∀ d ∈ A, (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 5) ∧ m ∣ d ∧ d / m ∉ B)
    (hB : ∀ b ∈ B, 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 5) :
    ∑ d ∈ A, (1 : ℚ) / d < (15 / 4 - ∑ b ∈ B, (1 : ℚ) / b) / m := by
  classical
  let A' := A.image (· / m)
  have hinj : Set.InjOn (· / m) (A : Set ℕ) := by
    intro x hx y hy hxy
    dsimp at hxy
    calc x = m * (x / m) := (Nat.mul_div_cancel' (hA x hx).2.1).symm
      _ = m * (y / m) := by rw [hxy]
      _ = y := Nat.mul_div_cancel' (hA y hy).2.1
  have hdisj : Disjoint A' B := by
    rw [Finset.disjoint_left]
    intro q hq hqB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact (hA d hd).2.2 hqB
  have hU : ∀ q ∈ A' ∪ B, 0 < q ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ≤ 5 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqB
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hqA
      have hd_sm := (hA d hd).1
      have hm_mul : m * (d / m) = d := Nat.mul_div_cancel' (hA d hd).2.1
      exact ⟨Nat.pos_of_mul_pos_left (hm_mul.symm ▸ hd_sm.1),
        fun p hp hpd => hd_sm.2 p hp (hm_mul ▸ dvd_mul_of_dvd_right hpd m)⟩
    · exact hB q hqB
  have hlt := sum_inv_threePrimeSmooth_lt (A' ∪ B) hU
  rw [Finset.sum_union hdisj] at hlt
  have hA'_sum : ∑ d ∈ A, (1 : ℚ) / d = (∑ q ∈ A', (1 : ℚ) / q) / m := by
    rw [Finset.sum_image hinj, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hm_mul : d = m * (d / m) := (Nat.mul_div_cancel' (hA d hd).2.1).symm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    conv_lhs => rw [hm_mul]
    push_cast; field_simp
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  rw [hA'_sum, div_lt_div_iff_of_pos_right hmQ]
  linarith

theorem sum_inv_fourPrimeSmooth_multiple_lt {m : ℕ} (hm : 0 < m) (A B : Finset ℕ)
    (hA : ∀ d ∈ A, (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 7) ∧ m ∣ d ∧ d / m ∉ B)
    (hB : ∀ b ∈ B, 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 7) :
    ∑ d ∈ A, (1 : ℚ) / d < (35 / 8 - ∑ b ∈ B, (1 : ℚ) / b) / m := by
  classical
  let A' := A.image (· / m)
  have hinj : Set.InjOn (· / m) (A : Set ℕ) := by
    intro x hx y hy hxy
    dsimp at hxy
    calc x = m * (x / m) := (Nat.mul_div_cancel' (hA x hx).2.1).symm
      _ = m * (y / m) := by rw [hxy]
      _ = y := Nat.mul_div_cancel' (hA y hy).2.1
  have hdisj : Disjoint A' B := by
    rw [Finset.disjoint_left]
    intro q hq hqB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact (hA d hd).2.2 hqB
  have hU : ∀ q ∈ A' ∪ B, 0 < q ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ≤ 7 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqB
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hqA
      have hd_sm := (hA d hd).1
      have hm_mul : m * (d / m) = d := Nat.mul_div_cancel' (hA d hd).2.1
      exact ⟨Nat.pos_of_mul_pos_left (hm_mul.symm ▸ hd_sm.1),
        fun p hp hpd => hd_sm.2 p hp (hm_mul ▸ dvd_mul_of_dvd_right hpd m)⟩
    · exact hB q hqB
  have hlt := sum_inv_fourPrimeSmooth_lt (A' ∪ B) hU
  rw [Finset.sum_union hdisj] at hlt
  have hA'_sum : ∑ d ∈ A, (1 : ℚ) / d = (∑ q ∈ A', (1 : ℚ) / q) / m := by
    rw [Finset.sum_image hinj, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hm_mul : d = m * (d / m) := (Nat.mul_div_cancel' (hA d hd).2.1).symm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    conv_lhs => rw [hm_mul]
    push_cast; field_simp
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  rw [hA'_sum, div_lt_div_iff_of_pos_right hmQ]
  linarith

theorem sum_inv_fourPrimeSmooth_ge_twenty_five_lt (A : Finset ℕ)
    (hA : ∀ d ∈ A, (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 7) ∧ 25 ≤ d) :
    ∑ d ∈ A, (1 : ℚ) / d < 325 / 336 := by
  let B : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24}
  have h5040 : 0 < 5040 ∧ ∀ p : ℕ, p.Prime → p ∣ 5040 → p ≤ 7 := by
    have h2 : 0 < 2 ∧ ∀ p : ℕ, p.Prime → p ∣ 2 → p ≤ 7 :=
      ⟨by norm_num, fun p _ hd => le_trans (Nat.le_of_dvd (by norm_num) hd) (by norm_num)⟩
    have h3 : 0 < 3 ∧ ∀ p : ℕ, p.Prime → p ∣ 3 → p ≤ 7 :=
      ⟨by norm_num, fun p _ hd => le_trans (Nat.le_of_dvd (by norm_num) hd) (by norm_num)⟩
    have h5 : 0 < 5 ∧ ∀ p : ℕ, p.Prime → p ∣ 5 → p ≤ 7 :=
      ⟨by norm_num, fun p _ hd => le_trans (Nat.le_of_dvd (by norm_num) hd) (by norm_num)⟩
    have h7 : 0 < 7 ∧ ∀ p : ℕ, p.Prime → p ∣ 7 → p ≤ 7 :=
      ⟨by norm_num, fun p _ hd => Nat.le_of_dvd (by norm_num) hd⟩
    have hmul : 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 = 5040 := by norm_num
    rw [← hmul]
    exact smooth4_mul
      (smooth4_mul
        (smooth4_mul
          (smooth4_mul
            (smooth4_mul
              (smooth4_mul (smooth4_mul h2 h2) h2) h2) h3) h3) h5) h7
  have hB : ∀ b ∈ B, 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 7 := by
    intro b hb
    have hbdvd : 0 < b ∧ b ∣ 5040 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨hbdvd.1, fun p hp hpb => h5040.2 p hp (dvd_trans hpb hbdvd.2)⟩
  have hAB : ∀ d ∈ A, (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 7) ∧ 1 ∣ d ∧ d / 1 ∉ B := by
    intro d hd
    refine ⟨(hA d hd).1, one_dvd d, ?_⟩
    rw [Nat.div_one]
    have h25 := (hA d hd).2
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hlt := sum_inv_fourPrimeSmooth_multiple_lt Nat.one_pos A B hAB hB
  have hBsum : ∑ b ∈ B, (1 : ℚ) / b = 1145 / 336 := by norm_num [B, Finset.sum_insert]
  have h325 : ((35 : ℚ) / 8 - 1145 / 336) / (1 : ℕ) = 325 / 336 := by norm_num
  rwa [hBsum, h325] at hlt

/-- **Minimum centraliser `≤ 24` (`c_min ≤ 24`).** -/
theorem exists_card_centralizer_le_twenty_four {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7) :
    ∃ g : G, Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ 24 := by
  classical
  by_contra hno
  let A : Finset ℕ :=
    Finset.univ.image (fun g : G => Nat.card (Subgroup.centralizer ({g} : Set G)))
  have hS : ∀ g x : G, g ∈ (Set.univ : Set G) → x * g * x⁻¹ ∈ (Set.univ : Set G) :=
    fun _ _ _ => trivial
  have hmemA : ∀ g ∈ (Set.univ : Set G),
      Nat.card (Subgroup.centralizer ({g} : Set G)) ∈ A :=
    fun g _ => Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have hcap := card_div_card_le_sum h Set.univ hS A hmemA
  have huniv : (Nat.card (Set.univ : Set G) : ℚ) / Nat.card G = 1 := by
    rw [Nat.card_univ]
    have hG0 : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact div_self hG0
  rw [huniv] at hcap
  have hA : ∀ d ∈ A, (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 7) ∧ 25 ≤ d := by
    intro d hd
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hd
    have hdvd : Nat.card (Subgroup.centralizer ({g} : Set G)) ∣ Nat.card G :=
      Subgroup.card_subgroup_dvd_card _
    refine ⟨⟨Nat.card_pos, fun p hp hpd => hprimes p hp (dvd_trans hpd hdvd)⟩, ?_⟩
    by_cases hle : Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ 24
    · exact absurd ⟨g, hle⟩ hno
    · omega
  have hlt := sum_inv_fourPrimeSmooth_ge_twenty_five_lt A hA
  linarith

end SmoothArithmeticAndMinCentralizer

section WreathAndJointKernel

private theorem pow_two_ge_succ (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private theorem two_pow_le_prod : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) → 2 ^ xs.length ≤ xs.prod
  | [], _ => by simp
  | x :: xs, h2 => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h2 x List.mem_cons_self)
      (two_pow_le_prod xs (fun y hy => h2 y (List.mem_cons_of_mem x hy)))

private theorem getElem_mul_two_pow_le_prod :
    ∀ (ds : List ℕ), (∀ d ∈ ds, 2 ≤ d) → ∀ (i : ℕ) (hi : i < ds.length),
      ds[i] * 2 ^ (ds.length - 1) ≤ ds.prod
  | [], _, _, hi => absurd hi (by simp)
  | d :: rest, h2, 0, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero, List.prod_cons]
    exact Nat.mul_le_mul_left d (two_pow_le_prod rest (fun y hy => h2 y (List.mem_cons_of_mem d hy)))
  | d :: rest, h2, i + 1, hi => by
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, List.prod_cons]
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hlen : rest.length = (rest.length - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))).symm
    have ih := getElem_mul_two_pow_le_prod rest (fun y hy => h2 y (List.mem_cons_of_mem d hy)) i hi'
    have hd2 : 2 ≤ d := h2 d List.mem_cons_self
    have hpow : 2 ^ rest.length = 2 * 2 ^ (rest.length - 1) := by
      conv_lhs => rw [hlen, pow_succ']
    calc rest[i] * 2 ^ rest.length
        = 2 * (rest[i] * 2 ^ (rest.length - 1)) := by rw [hpow]; ring
      _ ≤ d * rest.prod := Nat.mul_le_mul hd2 ih

private theorem foldr_max_mem :
    ∀ (xs : List ℕ), xs ≠ [] → xs.foldr max 0 ∈ xs ∧ ∀ x ∈ xs, x ≤ xs.foldr max 0
  | [], hne => absurd rfl hne
  | [x], _ => by simp
  | x :: y :: ys, _ => by
    obtain ⟨hmem, hmax⟩ := foldr_max_mem (y :: ys) (List.cons_ne_nil y ys)
    refine ⟨?_, ?_⟩
    · change max x ((y :: ys).foldr max 0) ∈ x :: y :: ys
      rcases le_total x ((y :: ys).foldr max 0) with hle | hge
      · rw [max_eq_right hle]; exact List.mem_cons_of_mem x hmem
      · rw [max_eq_left hge]; exact List.mem_cons_self
    · intro z hz
      change z ≤ max x ((y :: ys).foldr max 0)
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact le_max_left _ _
      · exact (hmax z hzy).trans (le_max_right _ _)

/-- **Wreath cycle centraliser arithmetic (`4 K ≤ C`).** -/
theorem four_mul_sum_le_outer_mul_prod (cycles : List (ℕ × ℕ × ℕ)) (hne : cycles ≠ [])
    (hd2 : ∀ t ∈ cycles, 2 ≤ t.2.2) (hhd4 : ∀ t ∈ cycles, 4 ≤ t.2.1 * t.2.2)
    {E : ℕ} (hEpos : 0 < E) (hEdvd : ∀ t ∈ cycles, t.1 * t.2.1 ∣ E) :
    4 * (cycles.map Prod.fst).sum ≤ E * (cycles.map (fun t => t.2.2)).prod := by
  classical
  have hmap_ne : cycles.map Prod.fst ≠ [] := by
    cases cycles with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨hLmem, hLmax⟩ := foldr_max_mem (cycles.map Prod.fst) hmap_ne
  set L := (cycles.map Prod.fst).foldr max 0
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hLmem
  rw [List.length_map] at hi_lt
  rw [List.getElem_map] at hi_eq
  let t0 := cycles[i]
  have ht0_mem : t0 ∈ cycles := List.getElem_mem hi_lt
  have hsum_le : (cycles.map Prod.fst).sum ≤ cycles.length * L := by
    have h1 := List.sum_le_card_nsmul (cycles.map Prod.fst) L hLmax
    simpa [List.length_map, smul_eq_mul] using h1
  have hj_pow : cycles.length ≤ 2 ^ (cycles.length - 1) := by
    have hpos : 0 < cycles.length := List.length_pos_of_ne_nil hne
    have h1 := pow_two_ge_succ (cycles.length - 1)
    omega
  have hE_ge : t0.1 * t0.2.1 ≤ E := Nat.le_of_dvd hEpos (hEdvd t0 ht0_mem)
  have hprod_ge : t0.2.2 * 2 ^ (cycles.length - 1) ≤ (cycles.map (fun t => t.2.2)).prod := by
    have hi_map : i < (cycles.map (fun t => t.2.2)).length := by simpa using hi_lt
    have h2_map : ∀ d ∈ cycles.map (fun t => t.2.2), 2 ≤ d := by
      intro d hd; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd; exact hd2 t ht
    simpa [t0] using getElem_mul_two_pow_le_prod (cycles.map (fun t => t.2.2)) h2_map i hi_map
  have hhd0 : 4 ≤ t0.2.1 * t0.2.2 := hhd4 t0 ht0_mem
  have hL_eq : t0.1 = L := hi_eq
  calc 4 * (cycles.map Prod.fst).sum
      ≤ 4 * (cycles.length * L) := Nat.mul_le_mul_left 4 hsum_le
    _ ≤ 4 * (2 ^ (cycles.length - 1) * L) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right L hj_pow)
    _ = L * 4 * 2 ^ (cycles.length - 1) := by ring
    _ ≤ L * (t0.2.1 * t0.2.2) * 2 ^ (cycles.length - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hhd0)
    _ = (t0.1 * t0.2.1) * (t0.2.2 * 2 ^ (cycles.length - 1)) := by rw [hL_eq]; ring
    _ ≤ E * (cycles.map (fun t => t.2.2)).prod := Nat.mul_le_mul hE_ge hprod_ge

private theorem sectionCentralizer_inf_le_inline {G : Type*} [Group G] (N M : Subgroup G) [N.Normal]
    (hZ : Subgroup.center ↥(M.map (QuotientGroup.mk' N)) = ⊥) :
    (Subgroup.centralizer (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))).comap
        (QuotientGroup.mk' N) ⊓ M ≤ N := by
  intro x hx
  have hxC : x ∈ (Subgroup.centralizer (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))).comap
      (QuotientGroup.mk' N) := hx.1
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at hxC
  let q : ↥(M.map (QuotientGroup.mk' N)) := ⟨QuotientGroup.mk' N x, ⟨x, hx.2, rfl⟩⟩
  have hqZ : q ∈ Subgroup.center ↥(M.map (QuotientGroup.mk' N)) := by
    rw [Subgroup.mem_center_iff]
    intro z; exact Subtype.ext (hxC z.1 z.2)
  rw [hZ, Subgroup.mem_bot] at hqZ
  exact (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hqZ)

private theorem card_inf_dvd_mul_card_section {G : Type*} [Group G] [Fintype G]
    (K N M : Subgroup G) [N.Normal] (hNM : N ≤ M) :
    ∃ r : ℕ, r ∣ Nat.card ↥(M.map (QuotientGroup.mk' N)) ∧
      Nat.card ↥(K ⊓ M) = r * Nat.card ↥(K ⊓ N) := by
  let φ : ↥(K ⊓ M) →* ↥(M.map (QuotientGroup.mk' N)) :=
    { toFun := fun x => ⟨QuotientGroup.mk' N x.1, ⟨x.1, x.2.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have h1 : Nat.card ↥(K ⊓ M) = Nat.card (↥(K ⊓ M) ⧸ φ.ker) * Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have h2 : Nat.card (↥(K ⊓ M) ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hker : Nat.card φ.ker = Nat.card ↥(K ⊓ N) := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1.1, x.1.2.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
        invFun := fun y => ⟨⟨y.1, y.2.1, hNM y.2.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2.2)⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  refine ⟨Nat.card φ.range, Subgroup.card_subgroup_dvd_card φ.range, ?_⟩
  rw [h1, h2, hker]

/-- **Smoothness of the joint conjugation kernel on centreless `p`-chief sections.** -/
theorem not_prime_dvd_card_of_le_sectionCentralizer {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (M : ℕ → Subgroup G) (hM_norm : ∀ i ≤ n, (M i).Normal)
    (hM0 : M 0 = ⊥) (hMn : M n = ⊤) (hM_mono : ∀ i < n, M i ≤ M (i + 1))
    (K : Subgroup G)
    (hstep : ∀ (i : ℕ) (hi : i < n),
      haveI := hM_norm i (Nat.le_of_lt hi)
      p ∣ Nat.card ↥((M (i + 1)).map (QuotientGroup.mk' (M i))) →
        Subgroup.center ↥((M (i + 1)).map (QuotientGroup.mk' (M i))) = ⊥ ∧
          K ≤ (Subgroup.centralizer
            ((M (i + 1)).map (QuotientGroup.mk' (M i)) : Set (G ⧸ M i))).comap
            (QuotientGroup.mk' (M i))) :
    ¬ p ∣ Nat.card K := by
  suffices key : ∀ k ≤ n, ¬ p ∣ Nat.card ↥(K ⊓ M k) by
    have hn := key n le_rfl
    rwa [hMn, inf_top_eq] at hn
  intro k hk
  induction k with
  | zero =>
    rw [hM0, inf_bot_eq, Subgroup.card_bot]
    exact hp.not_dvd_one
  | succ i ih =>
    have hi : i < n := Nat.lt_of_succ_le hk
    have _ : (M i).Normal := hM_norm i (Nat.le_of_lt hi)
    have ihi := ih (Nat.le_of_lt hi)
    by_cases hpsec : p ∣ Nat.card ↥((M (i + 1)).map (QuotientGroup.mk' (M i)))
    · obtain ⟨hZ, hKle⟩ := hstep i hi hpsec
      have heq : K ⊓ M (i + 1) = K ⊓ M i := by
        apply le_antisymm
        · intro x hx
          exact ⟨hx.1, sectionCentralizer_inf_le_inline (M i) (M (i + 1)) hZ ⟨hKle hx.1, hx.2⟩⟩
        · exact inf_le_inf_left K (hM_mono i hi)
      rwa [heq]
    · obtain ⟨r, hrdvd, hcard⟩ := card_inf_dvd_mul_card_section K (M i) (M (i + 1)) (hM_mono i hi)
      rw [hcard]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hpr | hpKi
      · exact hpsec (dvd_trans hpr hrdvd)
      · exact ihi hpKi

end WreathAndJointKernel

section SinglePrimeAndRadical

private theorem centralizer_mul_of_commute_of_coprime {G : Type*} [Group G] {x y : G}
    (hc : Commute x y) (hco : (orderOf x).Coprime (orderOf y)) :
    Subgroup.centralizer ({x * y} : Set G) =
      Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hco.symm
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime hco
  have hx : ((x * y) ^ orderOf y) ^ k = x := by
    rw [hc.mul_pow, pow_orderOf_eq_one, mul_one, hk]
  have hy : ((x * y) ^ orderOf x) ^ l = y := by
    rw [hc.mul_pow, pow_orderOf_eq_one, one_mul, hl]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have hg' : Commute g (x * y) := hg
    exact ⟨hx ▸ ((hg'.pow_right _).pow_right _).eq, hy ▸ ((hg'.pow_right _).pow_right _).eq⟩
  · rintro ⟨h1, h2⟩
    exact (Commute.mul_right h1 h2 : Commute g (x * y)).eq

private theorem exists_conj_of_card_centralizer_inf_eq {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x y y' : G} (hxy : Commute x y) (hxy' : Commute x y')
    (hco : (orderOf x).Coprime (orderOf y)) (hco' : (orderOf x).Coprime (orderOf y'))
    (hcard : Nat.card ↥(Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y}) =
      Nat.card ↥(Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y'})) :
    ∃ c : G, c * x = x * c ∧ c * y * c⁻¹ = y' := by
  have hconj : IsConj (x * y) (x * y') := isConj_of_card_centralizer_eq h (by
    rw [centralizer_mul_of_commute_of_coprime hxy hco,
      centralizer_mul_of_commute_of_coprime hxy' hco', hcard])
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hpow : c * (x * y) ^ (orderOf y * orderOf y') * c⁻¹ =
      (x * y') ^ (orderOf y * orderOf y') := by
    rw [← hc, conj_pow]
  have e1 : (x * y) ^ (orderOf y * orderOf y') = x ^ (orderOf y * orderOf y') := by
    rw [hxy.mul_pow, pow_mul y, pow_orderOf_eq_one, one_pow, mul_one]
  have e2 : (x * y') ^ (orderOf y * orderOf y') = x ^ (orderOf y * orderOf y') := by
    rw [hxy'.mul_pow, mul_comm (orderOf y), pow_mul y', pow_orderOf_eq_one, one_pow, mul_one]
  rw [e1, e2] at hpow
  have hco2 : (orderOf y * orderOf y').Coprime (orderOf x) :=
    Nat.Coprime.mul_left hco.symm hco'.symm
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hco2
  have hcx : Commute c (x ^ (orderOf y * orderOf y')) := mul_inv_eq_iff_eq_mul.mp hpow
  have hcx' : Commute c x := hk ▸ hcx.pow_right k
  refine ⟨c, hcx'.eq, ?_⟩
  have h1 : c * y * c⁻¹ = (c * x * c⁻¹)⁻¹ * (c * (x * y) * c⁻¹) := by group
  have h2 : c * x * c⁻¹ = x := by rw [hcx'.eq]; group
  rw [h1, hc, h2]; group

private theorem card_centralizer_subgroup {G : Type*} [Group G] (H : Subgroup G) (y : H) :
    Nat.card (Subgroup.centralizer ({y} : Set H)) =
      Nat.card ↥(H ⊓ Subgroup.centralizer ({(y : G)} : Set G)) := by
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.1.1, z.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp z.2))⟩
      invFun := fun z => ⟨⟨z.1, z.property.1⟩, Subgroup.mem_centralizer_singleton_iff.mpr
          (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp z.property.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem isConj_in_centralizer_of_coprime {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x : G} {y z : Subgroup.centralizer ({x} : Set G)}
    (hy : (orderOf x).Coprime (orderOf y)) (hz : (orderOf x).Coprime (orderOf z))
    (hc : Nat.card (Subgroup.centralizer {y}) = Nat.card (Subgroup.centralizer {z})) :
    IsConj y z := by
  have hxy := (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm
  have hxz := (Subgroup.mem_centralizer_singleton_iff.mp z.2).symm
  rw [card_centralizer_subgroup, card_centralizer_subgroup] at hc
  rw [Subgroup.orderOf_mk] at hy hz
  obtain ⟨c, hcx, hcy⟩ := exists_conj_of_card_centralizer_inf_eq h hxy hxz hy hz hc
  exact isConj_iff.mpr ⟨⟨c, Subgroup.mem_centralizer_singleton_iff.mpr hcx⟩, Subtype.ext hcy⟩

private theorem card_centralizer_equiv {C D : Type*} [Group C] [Group D] (e : C ≃* D) (y : C) :
    Nat.card (Subgroup.centralizer {y}) = Nat.card (Subgroup.centralizer {e y}) := by
  apply Nat.card_congr
  apply e.toEquiv.subtypeEquiv
  intro c
  simp only [Subgroup.mem_centralizer_singleton_iff]
  change c * y = y * c ↔ e c * e y = e y * e c
  rw [← map_mul, ← map_mul, e.injective.eq_iff]

private theorem card_centralizer_one_prod {A B : Type*} [Group A] [Group B] (b : B) :
    Nat.card (Subgroup.centralizer ({(1, b)} : Set (A × B))) =
      Nat.card A * Nat.card (Subgroup.centralizer {b}) := by
  have h : Subgroup.centralizer ({(1, b)} : Set (A × B)) = (⊤ : Subgroup A).prod
      (Subgroup.centralizer {b}) := by
    ext v; rw [Subgroup.mem_prod]; simp [Subgroup.mem_centralizer_singleton_iff, Prod.ext_iff]
  rw [h, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top]

theorem hasDistinctConjClassSizes_centralizer_factor {G A B : Type*}
    [Group G] [Fintype G] [Group A] [Group B] [Fintype B]
    (h : HasDistinctConjClassSizes G) {x : G}
    (e : A × B ≃* Subgroup.centralizer ({x} : Set G))
    (hco : (orderOf x).Coprime (Nat.card B)) : HasDistinctConjClassSizes B := by
  classical
  intro u v huv
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b, rfl⟩ := Quotient.exists_rep v
  change conjClassCard (ConjClasses.mk a) = conjClassCard (ConjClasses.mk b) at huv
  change ConjClasses.mk a = ConjClasses.mk b
  have ha := conjClassCard_mk_mul_card_centralizer a
  have hb := conjClassCard_mk_mul_card_centralizer b
  rw [huv] at ha
  have hab := Nat.eq_of_mul_eq_mul_left (show 0 < conjClassCard (ConjClasses.mk b) by
    have : Nonempty (ConjClasses.mk b).carrier := ⟨⟨b, IsConj.refl _⟩⟩
    exact Nat.card_pos) (ha.trans hb.symm)
  have hcop (t : B) : (orderOf x).Coprime (orderOf (e (1, t))) := by
    rw [e.orderOf_eq, Prod.orderOf, orderOf_one, Nat.lcm_one_left]
    exact hco.coprime_dvd_right (orderOf_dvd_natCard t)
  have hcard (t : B) : Nat.card (Subgroup.centralizer {e (1, t)}) =
      Nat.card A * Nat.card (Subgroup.centralizer {t}) :=
    (card_centralizer_equiv e (1, t)).symm.trans (card_centralizer_one_prod t)
  have hc := isConj_in_centralizer_of_coprime h (hcop a) (hcop b) (by rw [hcard, hcard, hab])
  obtain ⟨w, hw⟩ := isConj_iff.mp hc
  have hw' := congrArg (fun c => (e.symm c).2) hw
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, Prod.snd_mul, Prod.snd_inv] at hw'
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(e.symm w).2, hw'⟩)

/-- **General cyclic Hall centraliser complement descent (no solvability).** -/
theorem exists_ah_complement_in_centralizer {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x : G} {m : ℕ}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = orderOf x * m)
    (hco : (orderOf x).Coprime m) :
    ∃ B : Subgroup (Subgroup.centralizer ({x} : Set G)), Nat.card B = m ∧
      @HasDistinctConjClassSizes B _ (Fintype.ofFinite B) := by
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  let z : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let Z := Subgroup.zpowers z
  have hZ : Nat.card Z = orderOf x := by rw [Nat.card_zpowers, Subgroup.orderOf_mk]
  have hcent : Z ≤ Subgroup.center C := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr
    intro c
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.2))
  have _ : Z.Normal := ⟨fun a ha c => by
    have hca := Subgroup.mem_center_iff.mp (hcent ha) c
    rwa [hca, mul_inv_cancel_right]⟩
  have hidx : Z.index = m := Nat.eq_of_mul_eq_mul_left (orderOf_pos x) (by
    rw [← hZ, Z.card_mul_index, hZ]; exact hc)
  obtain ⟨B, hB⟩ := Subgroup.exists_right_complement'_of_coprime (N := Z) (by rwa [hZ, hidx])
  have hBm := hB.symm.index_eq_card.symm.trans hidx
  refine ⟨B, hBm, ?_⟩
  let f : Z × B →* C := Z.subtype.noncommCoprod B.subtype
    (fun a b => (Subgroup.mem_center_iff.mp (hcent a.2) b.1).symm)
  exact @hasDistinctConjClassSizes_centralizer_factor G Z B _ _ _ _ (Fintype.ofFinite B) h x
    (MulEquiv.ofBijective f hB) (hBm ▸ hco)

theorem centralizer_hall_index_eq_one_or_six {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3)))
    {x : G} (hx : x ≠ 1) {m : ℕ}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = orderOf x * m)
    (hco : (orderOf x).Coprime m) : m = 1 ∨ m = 6 := by
  obtain ⟨B, hBm, hB⟩ := exists_ah_complement_in_centralizer h hc hco
  classical
  let _ := Fintype.ofFinite B
  by_cases hm : m = 1
  · exact Or.inl hm
  · have hmpos : 0 < m := hBm ▸ Nat.card_pos
    have _ : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hox : 1 < orderOf x := by
      have ho := orderOf_pos x
      have hn := mt orderOf_eq_one_iff.mp hx
      omega
    have hlt : Nat.card B < Nat.card G := by
      have hle := (Subgroup.centralizer ({x} : Set G)).card_le_card_group
      rw [hc] at hle; rw [hBm]
      exact lt_of_lt_of_le (lt_mul_of_one_lt_left hmpos hox) hle
    obtain ⟨e⟩ := ih B hlt hB
    right
    rw [← hBm, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide

theorem exists_quotient_orderOf_eq_prime_and_card_centralizer_le_six_mul
    {G : Type} [Group G] [Fintype G] (h : HasDistinctConjClassSizes G)
    (ih : ∀ (M : Type) [Group M] [Fintype M] [Nontrivial M],
      Nat.card M < Nat.card G → HasDistinctConjClassSizes M →
      Nonempty (M ≃* Equiv.Perm (Fin 3)))
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Nat.card G) (hnot_sq : ¬ q ^ 2 ∣ Nat.card G)
    (K : Subgroup G) [K.Normal] (hK : ¬ q ∣ Nat.card K) :
    ∃ y : G ⧸ K, orderOf y = q ∧
      Nat.card (Subgroup.centralizer ({y} : Set (G ⧸ K))) ≤ 6 * q := by
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q hdvd
  have hx1 : x ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx; exact hq.ne_one hx.symm
  let C := Subgroup.centralizer ({x} : Set G)
  let z : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hqdvdC : q ∣ Nat.card C := by
    have hz : orderOf z = q := by rw [Subgroup.orderOf_mk, hx]
    rw [← hz]; exact orderOf_dvd_natCard z
  obtain ⟨m, hm⟩ := hqdvdC
  have hnot_qm : ¬ q ∣ m := by
    intro hqm; obtain ⟨t, rfl⟩ := hqm
    have hC_G : Nat.card C ∣ Nat.card G := Subgroup.card_subgroup_dvd_card C
    apply hnot_sq
    refine dvd_trans ⟨t, ?_⟩ hC_G
    rw [hm]; ring
  have hco : (orderOf x).Coprime m := by
    rw [hx]; exact hq.coprime_iff_not_dvd.mpr hnot_qm
  have hm16 := centralizer_hall_index_eq_one_or_six h ih hx1 (hx.symm ▸ hm) hco
  have hCle : Nat.card C ≤ 6 * q := by rcases hm16 with rfl | rfl <;> omega
  let y : G ⧸ K := QuotientGroup.mk' K x
  have hy_dvd : orderOf y ∣ q := hx ▸ orderOf_map_dvd (QuotientGroup.mk' K) x
  have hy_ne1 : y ≠ 1 := by
    intro hy1
    let x' : K := ⟨x, (QuotientGroup.eq_one_iff x).mp hy1⟩
    have hx'_ord : orderOf x' = q := by rw [Subgroup.orderOf_mk, hx]
    exact hK (hx'_ord ▸ orderOf_dvd_natCard x')
  have hy_ord : orderOf y = q := by
    rcases (Nat.dvd_prime hq).mp hy_dvd with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hy_ne1
    · exact hq'
  exact ⟨y, hy_ord, (card_centralizer_quotient_le K x).trans hCle⟩

private theorem isSolvable_of_prime_card {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hc : Nat.card H = p) : Group.IsSolvable H := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic H := isCyclic_of_prime_card hc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine Group.isSolvable_of_comm (fun a b => ?_)
  obtain ⟨m, rfl⟩ := hg a
  obtain ⟨n, rfl⟩ := hg b
  rw [← zpow_add, ← zpow_add, add_comm]

theorem isSolvable_of_card_le_six (H : Type*) [Group H] [Finite H] (hle : Nat.card H ≤ 6) :
    Group.IsSolvable H := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hcard : Nat.card H
  · have _ : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by omega)
    infer_instance
  · exact isSolvable_of_prime_card Nat.prime_two hcard
  · exact isSolvable_of_prime_card Nat.prime_three hcard
  · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by omega)
    let A := Subgroup.zpowers a
    have hAcard : Nat.card A = 2 := by rw [Nat.card_zpowers, ha]
    have hAidx : A.index = 2 := by have hm := A.index_mul_card; rw [hAcard, hcard] at hm; omega
    have _ : A.Normal := Subgroup.normal_of_index_eq_two hAidx
    have _ : Group.IsSolvable A := isSolvable_of_prime_card Nat.prime_two hAcard
    have _ : Group.IsSolvable (H ⧸ A) := isSolvable_of_prime_card Nat.prime_two hAidx
    exact (Group.isSolvable_iff_subgroup_quotient A).mpr ⟨inferInstance, inferInstance⟩
  · exact isSolvable_of_prime_card Nat.prime_five hcard
  · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by omega)
    let A := Subgroup.zpowers a
    have hAcard : Nat.card A = 3 := by rw [Nat.card_zpowers, ha]
    have hAidx : A.index = 2 := by have hm := A.index_mul_card; rw [hAcard, hcard] at hm; omega
    have _ : A.Normal := Subgroup.normal_of_index_eq_two hAidx
    have _ : Group.IsSolvable A := isSolvable_of_prime_card Nat.prime_three hAcard
    have _ : Group.IsSolvable (H ⧸ A) := isSolvable_of_prime_card Nat.prime_two hAidx
    exact (Group.isSolvable_iff_subgroup_quotient A).mpr ⟨inferInstance, inferInstance⟩

/-- Existence of the normal solvable radical `R = Rad(G)`. -/
theorem exists_normal_solvable_radical (G : Type*) [Group G] [Fintype G] :
    ∃ (R : Subgroup G) (_ : R.Normal), Group.IsSolvable R ∧
      ∀ L : Subgroup (G ⧸ R), L.Normal → Group.IsSolvable L → L = ⊥ := by
  classical
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N)
  have hbot : (⊥ : Subgroup G) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨R, hRS, hRmax⟩ := Finset.exists_max_image S (fun N => Nat.card N) ⟨⊥, hbot⟩
  obtain ⟨hRnorm, hRsolv⟩ := (Finset.mem_filter.mp hRS).2
  have _ : R.Normal := hRnorm
  refine ⟨R, hRnorm, hRsolv, ?_⟩
  intro L hLnorm hLsolv
  let M : Subgroup G := L.comap (QuotientGroup.mk' R)
  have hMnorm : M.Normal :=
    ⟨fun x hx g => by
      change QuotientGroup.mk' R (g * x * g⁻¹) ∈ L
      rw [map_mul, map_mul, map_inv]
      exact hLnorm.conj_mem _ hx _⟩
  have hRM : R ≤ M := by
    intro x hx
    change QuotientGroup.mk' R x ∈ L
    have hmk1 : QuotientGroup.mk' R x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hmk1]
    exact L.one_mem
  let f : M →* L :=
    { toFun := fun x => ⟨QuotientGroup.mk' R x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  let g : R →* M :=
    { toFun := fun x => ⟨x.1, hRM x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : f.ker ≤ g.range := fun x hx =>
    ⟨⟨x.1, (QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val hx)⟩, rfl⟩
  have hMsolv : Group.IsSolvable M := Group.isSolvable_of_ker_le_range g f hker
  have hMS : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ M, hMnorm, hMsolv⟩
  have hcard_le : Nat.card M ≤ Nat.card R := hRmax M hMS
  let sR : Finset G := Finset.univ.filter (· ∈ R)
  let sM : Finset G := Finset.univ.filter (· ∈ M)
  have hs_sub : sR ⊆ sM := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hRM (Finset.mem_filter.mp hx).2⟩
  have hsR_card : sR.card = Nat.card R := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hsM_card : sM.card = Nat.card M := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hs_eq : sR = sM := Finset.eq_of_subset_of_card_le hs_sub (by omega)
  have hMR : M = R := by
    ext x
    have h1 : x ∈ sM ↔ x ∈ sR := by rw [hs_eq]
    simpa [sM, sR] using h1
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R q
  have hxM : x ∈ M := hq
  rw [hMR] at hxM
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hxM)

/-- No normal subgroup of prime order `q ≥ 5` occurs in a group `Q` with `x ~ x⁻¹` and `x ~ x²` on
order-`q` elements. -/
theorem false_of_normal_card_prime_ge_five {Q : Type*} [Group Q] [Fintype Q]
    (hinv : ∀ x : Q, IsConj x x⁻¹)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hsq : ∀ x : Q, orderOf x = q → IsConj x (x ^ 2))
    (A : Subgroup Q) [A.Normal] (hA : Nat.card A = q) : False := by
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := A) q (by rw [hA])
  have haQ : orderOf (a.1 : Q) = q := by rwa [← Subgroup.orderOf_mk a.1 a.2]
  have hzpow_top : Subgroup.zpowers a = ⊤ := by
    have hcard_z : Nat.card (Subgroup.zpowers a) = q := by rw [Nat.card_zpowers, ha]
    have hm := (Subgroup.zpowers a).index_mul_card
    rw [hcard_z, hA] at hm
    have hidx1 : (Subgroup.zpowers a).index = 1 := by have := hq.pos; nlinarith
    exact Subgroup.index_eq_one.mp hidx1
  have hAut_comm : ∀ u v : MulAut A, u * v = v * u := by
    intro u v
    have hua : u a ∈ (⊤ : Subgroup A) := Subgroup.mem_top _
    have hva : v a ∈ (⊤ : Subgroup A) := Subgroup.mem_top _
    rw [← hzpow_top, Subgroup.mem_zpowers_iff] at hua hva
    obtain ⟨m, hm⟩ := hua; obtain ⟨n, hn⟩ := hva
    apply MulEquiv.ext
    intro x
    have hx : x ∈ (⊤ : Subgroup A) := Subgroup.mem_top _
    rw [← hzpow_top, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨r, rfl⟩ := hx
    simp only [MulAut.mul_apply, map_zpow, ← hm, ← hn, ← zpow_mul]
    congr 1; ring
  obtain ⟨g, hg⟩ := isConj_iff.mp (hsq a.1 haQ)
  obtain ⟨c, hc⟩ := isConj_iff.mp (hinv g)
  let act : Q →* MulAut A := MulAut.conjNormal
  have hact_inv : act g = (act g)⁻¹ := by
    have h1 := congrArg act hc
    simp only [map_mul, map_inv] at h1
    calc act g = act g * act c * (act c)⁻¹ := by group
      _ = act c * act g * (act c)⁻¹ := by rw [hAut_comm (act c) (act g)]
      _ = (act g)⁻¹ := h1
  have hact_sq : act g * act g = 1 := mul_eq_one_iff_eq_inv.mpr hact_inv
  have hga : act g a = a ^ 2 := Subtype.ext (by
    change g * a.1 * g⁻¹ = (a ^ 2).1; rw [Subgroup.coe_pow, hg])
  have hga2 : (act g * act g) a = a ^ 4 := by
    rw [MulAut.mul_apply, hga, map_pow, hga, ← pow_mul]
  rw [hact_sq, MulAut.one_apply] at hga2
  have ha3 : (a.1 : Q) ^ 3 = 1 := by
    have h4 : (a.1 : Q) ^ 4 = a.1 := congrArg Subtype.val hga2.symm
    calc (a.1 : Q) ^ 3 = a.1 ^ 4 * a.1⁻¹ := by group
      _ = a.1 * a.1⁻¹ := by rw [h4]
      _ = 1 := mul_inv_cancel a.1
  have hdvd : q ∣ 3 := haQ ▸ orderOf_dvd_of_pow_eq_one ha3
  have hle3 : q ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **GLX-free radical smoothness at single primes:** In any finite ah-group `G`, no prime `p ≥ 5`
with `¬ p ^ 2 ∣ |G|` divides the order of any normal solvable subgroup `R ◁ G`. -/
theorem not_prime_dvd_card_solvable_normal_of_not_sq_dvd {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnot_sq : ¬ p ^ 2 ∣ Nat.card G) (R : Subgroup G) [R.Normal] (hRsolv : Group.IsSolvable R) :
    ¬ p ∣ Nat.card R := by
  classical
  intro hpR
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun M : Subgroup G => M.Normal ∧ Group.IsSolvable M ∧ p ∣ Nat.card M)
  have hRS : R ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ R, inferInstance, hRsolv, hpR⟩
  obtain ⟨M, hMS, hMmin⟩ := Finset.exists_min_image S (fun M => Nat.card M) ⟨R, hRS⟩
  obtain ⟨hMnorm, hMsolv, hpM⟩ := (Finset.mem_filter.mp hMS).2
  have _ : M.Normal := hMnorm
  have _ : Group.IsSolvable M := hMsolv
  let N : Subgroup G := ⁅M, M⁆
  have hNnorm : N.Normal := Subgroup.commutator_normal M M
  have _ : N.Normal := hNnorm
  have hNM : N ≤ M := M.commutator_le_self
  have hNsolv : Group.IsSolvable N := by
    let inc : N →* M := { toFun := fun x => ⟨x.1, hNM x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hinj : Function.Injective inc := fun x y hxy => Subtype.ext (congrArg (fun z : M => z.1) hxy)
    exact Group.isSolvable_of_isSolvable_injective hinj
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot; rw [hbot, Subgroup.card_bot] at hpM; exact hp.not_dvd_one hpM
  have hN_ne_M : N ≠ M := by
    intro heq
    obtain ⟨k, hk⟩ := hMsolv
    have hds : ∀ j : ℕ, (derivedSeries M j).map M.subtype = M := by
      intro j
      induction j with
      | zero => ext x; simp
      | succ j ih =>
        rw [derivedSeries_succ, Subgroup.map_commutator, ih]
        exact heq
    have hbot_eq := hds k
    rw [hk, Subgroup.map_bot] at hbot_eq
    exact hM_ne_bot hbot_eq.symm
  have hcard_lt : Nat.card N < Nat.card M := by
    let sN : Finset G := Finset.univ.filter (· ∈ N)
    let sM : Finset G := Finset.univ.filter (· ∈ M)
    have hs_sub : sN ⊆ sM := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hNM (Finset.mem_filter.mp hx).2⟩
    have hs_ne : sN ≠ sM := by
      intro hs_eq
      apply hN_ne_M
      ext x
      have h1 : x ∈ sN ↔ x ∈ sM := by rw [hs_eq]
      simpa [sN, sM] using h1
    have hsN : sN.card = Nat.card N := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    have hsM : sM.card = Nat.card M := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [← hsN, ← hsM]
    exact Finset.card_lt_card (lt_of_le_of_ne hs_sub hs_ne)
  have hnot_pN : ¬ p ∣ Nat.card N := by
    intro hpN
    have hNS : N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ N, hNnorm, hNsolv, hpN⟩
    exact Nat.not_lt.mpr (hMmin N hNS) hcard_lt
  let A : Subgroup (G ⧸ N) := M.map (QuotientGroup.mk' N)
  have hAnorm : A.Normal :=
    ⟨by
      rintro x ⟨m, hm, rfl⟩ g
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N g
      exact ⟨c * m * c⁻¹, hMnorm.conj_mem m hm c, by simp [map_mul, map_inv]⟩⟩
  have _ : A.Normal := hAnorm
  have hAcomm : ∀ x y : G ⧸ N, x ∈ A → y ∈ A → x * y = y * x := by
    rintro x y ⟨mx, hmx, rfl⟩ ⟨my, hmy, rfl⟩
    apply eq_of_mul_inv_eq_one
    have h1 : QuotientGroup.mk' N mx * QuotientGroup.mk' N my *
        (QuotientGroup.mk' N my * QuotientGroup.mk' N mx)⁻¹ =
        QuotientGroup.mk' N ⁅mx, my⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rw [h1]
    exact (QuotientGroup.eq_one_iff ⁅mx, my⁆).mpr (Subgroup.commutator_mem_commutator hmx hmy)
  have hMcard : Nat.card M = Nat.card A * Nat.card N := by
    let ψ : M →* A :=
      { toFun := fun x => ⟨QuotientGroup.mk' N x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
    have hψsurj : Function.Surjective ψ := by
      rintro ⟨_, ⟨m, hm, rfl⟩⟩; exact ⟨⟨m, hm⟩, rfl⟩
    have hkerN : Nat.card ψ.ker = Nat.card N := by
      apply Nat.card_congr
      refine
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
          invFun := fun y => ⟨⟨y.1, hNM y.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2)⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker, hkerN,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψsurj).toEquiv]
  have hpA : p ∣ Nat.card A := by
    rw [hMcard] at hpM
    rcases hp.dvd_mul.mp hpM with h1 | h2
    · exact h1
    · exact absurd h2 hnot_pN
  have hnot_sqA : ¬ p ^ 2 ∣ Nat.card A := by
    intro hsqA
    have hAQ : Nat.card A ∣ Nat.card (G ⧸ N) := Subgroup.card_subgroup_dvd_card A
    have hQG : Nat.card (G ⧸ N) ∣ Nat.card G :=
      ⟨Nat.card N, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩
    exact hnot_sq (dvd_trans hsqA (dvd_trans hAQ hQG))
  let B : Subgroup (G ⧸ N) :=
    { carrier := {x : G ⧸ N | x ∈ A ∧ x ^ p = 1}
      one_mem' := ⟨A.one_mem, one_pow p⟩
      mul_mem' := by
        rintro x y ⟨hxA, hxp⟩ ⟨hyA, hyp⟩
        refine ⟨A.mul_mem hxA hyA, ?_⟩
        have hc : Commute x y := hAcomm x y hxA hyA
        rw [hc.mul_pow, hxp, hyp, one_mul]
      inv_mem' := by
        rintro x ⟨hxA, hxp⟩
        exact ⟨A.inv_mem hxA, by rw [inv_pow, hxp, inv_one]⟩ }
  have _ : B.Normal :=
    ⟨fun x ⟨hxA, hxp⟩ g => ⟨hAnorm.conj_mem x hxA g, by rw [conj_pow, hxp, mul_one, mul_inv_cancel]⟩⟩
  have hBA : B ≤ A := fun _ hx => hx.1
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := A) p hpA
  have huB : u.1 ∈ B := ⟨u.2, by
    have h1 : orderOf (u.1 : G ⧸ N) = p := by rwa [← Subgroup.orderOf_mk u.1 u.2]
    rw [← h1, pow_orderOf_eq_one]⟩
  let u' : B := ⟨u.1, huB⟩
  have hpB : p ∣ Nat.card B := by
    have h1 : orderOf u' = p := by
      rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_mk u.1 u.2, hu]
    exact h1 ▸ orderOf_dvd_natCard u'
  have hBcard : Nat.card B = p := by
    obtain ⟨m, hm⟩ := hpB
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ Nat.card_pos)
    by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hm1
      have _ : Fact r.Prime := ⟨hr⟩
      have hrB : r ∣ Nat.card B := hm ▸ dvd_mul_of_dvd_right hrdvd p
      obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := B) r hrB
      have hvp : (v.1 : G ⧸ N) ^ p = 1 := v.2.2
      have hvr : orderOf (v.1 : G ⧸ N) = r := by rwa [← Subgroup.orderOf_mk v.1 v.2]
      have hrdvdp : r ∣ p := hvr ▸ orderOf_dvd_of_pow_eq_one hvp
      have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrdvdp
      rw [hreq] at hrdvd
      obtain ⟨t, rfl⟩ := hrdvd
      have hsqB : p ^ 2 ∣ Nat.card B := ⟨t, by rw [hm]; ring⟩
      exact absurd (dvd_trans hsqB (Subgroup.card_dvd_of_le hBA)) hnot_sqA
  have hQinv : ∀ x : G ⧸ N, IsConj x x⁻¹ := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_inv h g)
    exact isConj_iff.mpr ⟨QuotientGroup.mk' N c, by rw [← map_inv, ← map_mul, ← map_mul, hc, map_inv]⟩
  have hQsq : ∀ x : G ⧸ N, orderOf x = p → IsConj x (x ^ 2) := by
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    have hpdvd_g : p ∣ orderOf g := hx ▸ orderOf_map_dvd (QuotientGroup.mk' N) g
    obtain ⟨m, hm⟩ := hpdvd_g
    have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ orderOf_pos g)
    have hnot_pm : ¬ p ∣ m := by
      intro hpm; obtain ⟨t, rfl⟩ := hpm
      apply hnot_sq
      refine dvd_trans ⟨t, ?_⟩ (orderOf_dvd_natCard g)
      rw [hm]; ring
    have hcop_mp : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hnot_pm).symm
    obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime (hx.symm ▸ hcop_mp)
    let g0 : G := (g ^ m) ^ l
    have hg0_img : QuotientGroup.mk' N g0 = QuotientGroup.mk' N g := by
      simp only [g0, map_pow, hl]
    have hg0_pow : g0 ^ p = 1 := by
      simp only [g0]
      calc ((g ^ m) ^ l) ^ p = ((g ^ (p * m)) ^ l) := by group
        _ = 1 := by rw [← hm, pow_orderOf_eq_one, one_pow]
    have hg0_ne1 : g0 ≠ 1 := by
      intro h1; rw [h1, map_one] at hg0_img
      rw [← hg0_img, orderOf_one] at hx
      exact hp.ne_one hx.symm
    have hg0_ord : orderOf g0 = p := by
      rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hg0_pow) with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hg0_ne1
      · exact hp'
    have hcop2 : (2 : ℕ).Coprime (orderOf g0) := by
      rw [hg0_ord]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2p => by
        have heq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
        omega)
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_pow_of_coprime h g0 hcop2)
    rw [← hg0_img]
    exact isConj_iff.mpr ⟨QuotientGroup.mk' N c, by
      rw [← map_inv, ← map_mul, ← map_mul, hc, map_pow]⟩
  exact false_of_normal_card_prime_ge_five hQinv hp hp5 hQsq B hBcard

private theorem mul_card_le_centralizer_of_not_prime_dvd {Q : Type*} [Group Q] [Fintype Q]
    {q : ℕ} (hq : q.Prime) {y : Q} (hy : orderOf y = q)
    (H : Subgroup Q) (hH_not_q : ¬ q ∣ Nat.card H)
    (hH_cent : H ≤ Subgroup.centralizer ({y} : Set Q)) :
    q * Nat.card H ≤ Nat.card (Subgroup.centralizer ({y} : Set Q)) := by
  classical
  let C := Subgroup.centralizer ({y} : Set Q)
  let z : C := ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let Z := Subgroup.zpowers z
  have hZcard : Nat.card Z = q := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy]
  have hZcent : Z ≤ Subgroup.center C := Subgroup.zpowers_le.mpr (by
    rw [Subgroup.mem_center_iff]
    intro c; exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.2))
  let H' : Subgroup C := H.comap C.subtype
  have hH'card : Nat.card H' = Nat.card H := by
    apply Nat.card_congr
    exact
      { toFun := fun u => ⟨u.1.1, u.2⟩
        invFun := fun v => ⟨⟨v.1, hH_cent v.2⟩, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let φ : Z × H' →* C := Z.subtype.noncommCoprod H'.subtype
    (fun a b => (Subgroup.mem_center_iff.mp (hZcent a.2) b.1).symm)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨a, b⟩ hab
    change a.1 * b.1 = 1 at hab
    have haH : a.1 ∈ H' := (eq_inv_of_mul_eq_one_left hab) ▸ inv_mem b.2
    let u : ↥(Z ⊓ H') := ⟨a.1, a.2, haH⟩
    have hu_dvd_Z : orderOf u ∣ q := by
      rw [← hZcard]
      have h1 : orderOf (⟨u.1, u.2.1⟩ : Z) = orderOf u := by simp [Subgroup.orderOf_mk]
      rw [← h1]; exact orderOf_dvd_natCard _
    have hu_dvd_H : orderOf u ∣ Nat.card H' := by
      have h1 : orderOf (⟨u.1, u.2.2⟩ : H') = orderOf u := by simp [Subgroup.orderOf_mk]
      rw [← h1]; exact orderOf_dvd_natCard _
    have hu1 : orderOf u = 1 := by
      rcases (Nat.dvd_prime hq).mp hu_dvd_Z with h1 | hq'
      · exact h1
      · rw [hq', hH'card] at hu_dvd_H; exact absurd hu_dvd_H hH_not_q
    have ha1 : a = 1 := Subtype.ext (show a.1 = 1 from congrArg Subtype.val (orderOf_eq_one_iff.mp hu1))
    have hb1 : b = 1 := by apply Subtype.ext; rw [ha1] at hab; simpa using hab
    simp [ha1, hb1]
  have hle : Nat.card (Z × H') ≤ Nat.card C := Nat.card_le_card_of_injective φ hφ_inj
  rwa [Nat.card_prod, hZcard, hH'card] at hle

/-- **Coprime-free `R1` almost-simplicity (`C_Q(M) = ⊥`).** -/
theorem centralizer_eq_bot_of_prime_exact_dvd {Q : Type*} [Group Q] [Fintype Q]
    (hRad : ∀ L : Subgroup Q, L.Normal → Group.IsSolvable L → L = ⊥)
    {q : ℕ} (hq : q.Prime) (hnot_sq : ¬ q ^ 2 ∣ Nat.card Q)
    {y : Q} (hy : orderOf y = q)
    (hCy : Nat.card (Subgroup.centralizer ({y} : Set Q)) ≤ 6 * q)
    (M : Subgroup Q) [M.Normal] (hZM : Subgroup.center M = ⊥) (hqM : q ∣ Nat.card M) :
    Subgroup.centralizer (M : Set Q) = ⊥ := by
  have _ : Fact q.Prime := ⟨hq⟩
  have hQeq : Nat.card Q = Nat.card (Q ⧸ M) * Nat.card M :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup M
  have hnot_qQM : ¬ q ∣ Nat.card (Q ⧸ M) := by
    intro hqQM; apply hnot_sq; rw [pow_two, hQeq]; exact Nat.mul_dvd_mul hqQM hqM
  have hyM : y ∈ M := by
    let ybar := QuotientGroup.mk' M y
    have hd1 : orderOf ybar ∣ q := hy ▸ orderOf_map_dvd (QuotientGroup.mk' M) y
    have hd2 : orderOf ybar ∣ Nat.card (Q ⧸ M) := orderOf_dvd_natCard ybar
    rcases (Nat.dvd_prime hq).mp hd1 with h1 | hq'
    · exact (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp h1)
    · rw [hq'] at hd2; exact absurd hd2 hnot_qQM
  let N : Subgroup Q := Subgroup.centralizer (M : Set Q)
  have hNnorm : N.Normal :=
    ⟨fun x hx g => by
      rw [Subgroup.mem_centralizer_iff] at hx ⊢
      intro m hm
      have hgm : g⁻¹ * m * g ∈ M := by
        simpa [mul_assoc] using (inferInstance : M.Normal).conj_mem m hm g⁻¹
      have hc := hx (g⁻¹ * m * g) hgm
      calc m * (g * x * g⁻¹) = g * (g⁻¹ * m * g * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * m * g)) * g⁻¹ := by rw [hc]
        _ = g * x * g⁻¹ * m := by group⟩
  have hMN_bot : M ⊓ N = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hxZ : (⟨x, hx.1⟩ : M) ∈ Subgroup.center M := by
      rw [Subgroup.mem_center_iff]
      intro m; exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx.2 m.1 m.2)
    rw [hZM, Subgroup.mem_bot] at hxZ
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hxZ)
  have hnot_qN : ¬ q ∣ Nat.card N := by
    intro hqN
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) q hqN
    have hu_ord : orderOf (u.1 : Q) = q := by rw [← hu, Subgroup.orderOf_mk]
    let ubar := QuotientGroup.mk' M u.1
    have hd1 : orderOf ubar ∣ q := hu_ord ▸ orderOf_map_dvd (QuotientGroup.mk' M) u.1
    have hd2 : orderOf ubar ∣ Nat.card (Q ⧸ M) := orderOf_dvd_natCard ubar
    have huM : u.1 ∈ M := by
      rcases (Nat.dvd_prime hq).mp hd1 with h1 | hq'
      · exact (QuotientGroup.eq_one_iff u.1).mp (orderOf_eq_one_iff.mp h1)
      · rw [hq'] at hd2; exact absurd hd2 hnot_qQM
    have hu_bot : u.1 ∈ (⊥ : Subgroup Q) := hMN_bot ▸ ⟨huM, u.2⟩
    rw [Subgroup.mem_bot] at hu_bot; rw [hu_bot, orderOf_one] at hu_ord
    exact hq.ne_one hu_ord.symm
  have hN_le_Cy : N ≤ Subgroup.centralizer ({y} : Set Q) := fun z hz =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hz y hyM).symm
  have hmul := mul_card_le_centralizer_of_not_prime_dvd hq hy N hnot_qN hN_le_Cy
  have hNle6 : Nat.card N ≤ 6 := by have := hq.pos; nlinarith [hmul, hCy]
  exact hRad N hNnorm (isSolvable_of_card_le_six N hNle6)

/-- **Coprime-free `R1` bottom-layer `S^k` exclusion (`q ∣ |M|`).** -/
theorem false_of_prime_not_dvd_card_power_normal {Q S : Type*} [Group Q] [Fintype Q]
    [Group S] [Fintype S] {q k : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hS60 : 60 ≤ Nat.card S) (hAutS : ¬ q ∣ Nat.card (MulAut S))
    {y : Q} (hy : orderOf y = q)
    (hCy : Nat.card (Subgroup.centralizer ({y} : Set Q)) ≤ 6 * q)
    (M : Subgroup Q) [M.Normal] (hnot_qM : ¬ q ∣ Nat.card M)
    (e : (Fin k → S) ≃* M)
    (σ : Equiv.Perm (Fin k)) (φ : Fin k → MulAut S)
    (hact : ∀ (f : Fin k → S) (i : Fin k),
      e.symm ⟨y * (e f).1 * y⁻¹, (inferInstance : M.Normal).conj_mem _ (e f).2 y⟩ i =
        φ i (f (σ⁻¹ i))) :
    False := by
  classical
  have _ : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let iterAut : ℕ → Fin k → MulAut S :=
    Nat.rec (fun _ => 1) (fun n ih j => φ ((σ ^ (n + 1)) j) * ih j)
  let singleAt (j : Fin k) (s : S) : Fin k → S := fun i => if i = j then s else 1
  let α : MulAut (Fin k → S) :=
    { toFun := fun f i => φ i (f (σ⁻¹ i))
      invFun := fun g i => (φ (σ i)).symm (g (σ i))
      left_inv := fun f => by
        ext i
        have h1 : σ⁻¹ (σ i) = i := by
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        change (φ (σ i)).symm (φ (σ i) (f (σ⁻¹ (σ i)))) = f i
        rw [MulEquiv.symm_apply_apply, h1]
      right_inv := fun g => by
        ext i
        have h1 : σ (σ⁻¹ i) = i := by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        change φ i ((φ (σ (σ⁻¹ i))).symm (g (σ (σ⁻¹ i)))) = g i
        rw [h1, MulEquiv.apply_symm_apply]
      map_mul' := fun f g => by ext i; simp }
  have hα_conj : ∀ f : Fin k → S, (e (α f)).1 = y * (e f).1 * y⁻¹ := by
    intro f
    have h1 : α f = e.symm ⟨y * (e f).1 * y⁻¹, (inferInstance : M.Normal).conj_mem _ (e f).2 y⟩ := by
      ext i; exact (hact f i).symm
    rw [h1, MulEquiv.apply_symm_apply]
  have hα_pow_conj : ∀ (n : ℕ) (f : Fin k → S),
      (e ((α ^ n) f)).1 = y ^ n * (e f).1 * (y ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      have hstep : (α ^ (m + 1)) f = α ((α ^ m) f) := by rw [pow_succ', MulAut.mul_apply]
      rw [hstep, hα_conj, ih, pow_succ']; group
  have hα_q : α ^ q = 1 := by
    ext f i
    have h1 := hα_pow_conj q f
    have hyq : y ^ q = 1 := hy ▸ pow_orderOf_eq_one y
    rw [hyq, one_mul, inv_one, mul_one] at h1
    exact congrFun (e.injective (Subtype.ext h1)) i
  have hα_single : ∀ (n : ℕ) (j : Fin k) (s : S),
      (α ^ n) (singleAt j s) = singleAt ((σ ^ n) j) (iterAut n j s) := by
    intro n
    induction n with
    | zero => intro j s; rfl
    | succ m ih =>
      intro j s
      have hstep : (α ^ (m + 1)) (singleAt j s) = α ((α ^ m) (singleAt j s)) := by
        rw [pow_succ', MulAut.mul_apply]
      rw [hstep, ih]
      ext i
      change φ i (singleAt ((σ ^ m) j) (iterAut m j s) (σ⁻¹ i)) =
        singleAt ((σ ^ (m + 1)) j) (iterAut (m + 1) j s) i
      by_cases hi : i = (σ ^ (m + 1)) j
      · subst hi
        have hinv : σ⁻¹ ((σ ^ (m + 1)) j) = (σ ^ m) j := by
          rw [pow_succ', ← Equiv.Perm.mul_apply, ← mul_assoc, inv_mul_cancel, one_mul]
        simp only [singleAt, hinv, ↓reduceIte]; rfl
      · have hinv : σ⁻¹ i ≠ (σ ^ m) j := by
          intro heq; apply hi
          rw [pow_succ', Equiv.Perm.mul_apply, ← heq, ← Equiv.Perm.mul_apply,
            mul_inv_cancel, Equiv.Perm.one_apply]
        simp only [singleAt, if_neg hinv, map_one, if_neg hi]
  have hσ_q : σ ^ q = 1 := by
    apply Equiv.ext
    intro j
    obtain ⟨s1, hs1⟩ := exists_ne (1 : S)
    have h1 := hα_single q j s1
    rw [hα_q] at h1
    have h2 := congrFun h1 j
    change singleAt j s1 j = singleAt ((σ ^ q) j) (iterAut q j s1) j at h2
    simp only [singleAt, ↓reduceIte] at h2
    change (σ ^ q) j = j
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h2
    exact hs1 h2
  have hψ_q : ∀ j : Fin k, iterAut q j = 1 := by
    intro j; ext s
    have h1 := hα_single q j s
    rw [hα_q, hσ_q] at h1
    have h2 := congrFun h1 j
    change singleAt j s j = singleAt j (iterAut q j s) j at h2
    simp only [singleAt, ↓reduceIte] at h2
    exact h2.symm
  let i0 : Fin k := ⟨0, hk⟩
  suffices hex : ∃ δ : S →* Q, Function.Injective δ ∧
      ∀ s : S, δ s ∈ M ∧ δ s ∈ Subgroup.centralizer ({y} : Set Q) by
    obtain ⟨δ, hδ_inj, hδ_mem⟩ := hex
    let H : Subgroup Q := δ.range
    have hH_le_M : H ≤ M := by rintro _ ⟨s, rfl⟩; exact (hδ_mem s).1
    have hH_le_Cy : H ≤ Subgroup.centralizer ({y} : Set Q) := by
      rintro _ ⟨s, rfl⟩; exact (hδ_mem s).2
    have hH_card : Nat.card H = Nat.card S :=
      Nat.card_congr (Equiv.ofInjective δ hδ_inj).symm
    have hnot_qH : ¬ q ∣ Nat.card H := fun hqH =>
      hnot_qM (dvd_trans hqH (Subgroup.card_dvd_of_le hH_le_M))
    have hmul := mul_card_le_centralizer_of_not_prime_dvd hq hy H hnot_qH hH_le_Cy
    have := hq.pos
    rw [hH_card] at hmul
    nlinarith [hmul, hCy, hS60]
  by_cases hfix : σ i0 = i0
  · have hσ_pow_i0 : ∀ n : ℕ, (σ ^ n) i0 = i0 := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    have hψ_pow : ∀ n : ℕ, iterAut n i0 = (φ i0) ^ n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih =>
        ext s
        change (φ ((σ ^ (m + 1)) i0) * iterAut m i0) s = ((φ i0) ^ (m + 1)) s
        rw [hσ_pow_i0 (m + 1), ih, pow_succ']
    have hφ_pow_q : (φ i0) ^ q = 1 := by rw [← hψ_pow q, hψ_q i0]
    have hφ_ord1 : orderOf (φ i0) = 1 := by
      have hd1 : orderOf (φ i0) ∣ q := orderOf_dvd_of_pow_eq_one hφ_pow_q
      have hd2 : orderOf (φ i0) ∣ Nat.card (MulAut S) := orderOf_dvd_natCard (φ i0)
      rcases (Nat.dvd_prime hq).mp hd1 with h1 | hq'
      · exact h1
      · rw [hq'] at hd2; exact absurd hd2 hAutS
    have hφ_eq1 : φ i0 = 1 := orderOf_eq_one_iff.mp hφ_ord1
    let δ0 : S →* (Fin k → S) :=
      { toFun := singleAt i0
        map_one' := by ext j; simp [singleAt]
        map_mul' := fun a b => by
          ext j; by_cases hj : j = i0
          · subst hj; simp [singleAt]
          · simp [singleAt, hj] }
    let δ : S →* Q := M.subtype.comp (e.toMonoidHom.comp δ0)
    have hδ0_inj : Function.Injective δ0 := fun a b hab => by
      simpa [δ0, singleAt] using congrFun hab i0
    refine ⟨δ, M.subtype_injective.comp (e.injective.comp hδ0_inj), ?_⟩
    intro s
    refine ⟨(e (δ0 s)).2, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 := hα_single 1 i0 s
    have hiter1 : iterAut 1 i0 s = s := by
      change (φ ((σ ^ 1) i0) * 1) s = s
      rw [pow_one, hfix, hφ_eq1, one_mul, MulAut.one_apply]
    rw [pow_one, pow_one, hfix, hiter1] at h1
    have h2 : α (δ0 s) = δ0 s := h1
    have h3 := hα_conj (δ0 s)
    rw [h2] at h3
    exact (eq_mul_of_mul_inv_eq h3.symm).symm
  · have horb_aux : ∀ {a b : ℕ}, a < b → b < q → (σ ^ a) i0 = (σ ^ b) i0 → False := by
      intro a b hlt hb hab
      let d : ℕ := b - a
      have hdiff_pos : 0 < d := by omega
      have hdiff_lt : d < q := by omega
      have hfix_d : (σ ^ d) i0 = i0 := by
        apply (σ ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a + d = b by omega, hab]
      have hcop : d.Coprime q :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt)).symm
      let Hfix : Subgroup (Equiv.Perm (Fin k)) := MulAction.stabilizer (Equiv.Perm (Fin k)) i0
      have hd_mem : σ ^ d ∈ Hfix := hfix_d
      have hq_mem : σ ^ q ∈ Hfix := by rw [hσ_q]; exact Hfix.one_mem
      have hgcd_mem : σ ^ Nat.gcd d q ∈ Hfix := by
        have hbez := Int.gcd_eq_gcd_ab (d : ℤ) (q : ℤ)
        have hcast : ((Nat.gcd d q : ℕ) : ℤ) =
            (d : ℤ) * Int.gcdA (d : ℤ) (q : ℤ) + (q : ℤ) * Int.gcdB (d : ℤ) (q : ℤ) := by
          exact_mod_cast hbez
        have hzpow : σ ^ (((Nat.gcd d q : ℕ) : ℤ)) ∈ Hfix := by
          rw [hcast, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          exact Hfix.mul_mem (Hfix.zpow_mem hd_mem _) (Hfix.zpow_mem hq_mem _)
        simpa using hzpow
      rw [hcop.gcd_eq_one, pow_one] at hgcd_mem
      exact hfix hgcd_mem
    have horb_inj : Function.Injective (fun t : Fin q => (σ ^ (t : ℕ)) i0) := by
      intro a b hab
      dsimp at hab
      rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
      · exact False.elim (horb_aux hlt b.isLt hab)
      · exact Fin.ext heq
      · exact False.elim (horb_aux hgt a.isLt hab.symm)
    let δ_coord : S →* (Fin k → S) :=
      { toFun := fun s i =>
          if h : ∃ t : Fin q, (σ ^ (t : ℕ)) i0 = i then
            iterAut (Classical.choose h).val i0 s
          else 1
        map_one' := by ext i; split_ifs with h; exact map_one _; rfl
        map_mul' := by
          intro s₁ s₂; ext i; simp only [Pi.mul_apply]
          split_ifs with h; exact map_mul _ _ _; simp }
    have hδ_coord_at : ∀ (s : S) (t : Fin q),
        δ_coord s ((σ ^ (t : ℕ)) i0) = iterAut (t : ℕ) i0 s := by
      intro s t
      have hex : ∃ u : Fin q, (σ ^ (u : ℕ)) i0 = (σ ^ (t : ℕ)) i0 := ⟨t, rfl⟩
      have hch : Classical.choose hex = t := horb_inj (Classical.choose_spec hex)
      change (if h : ∃ u : Fin q, (σ ^ (u : ℕ)) i0 = (σ ^ (t : ℕ)) i0 then
        iterAut (Classical.choose h).val i0 s else 1) = iterAut (t : ℕ) i0 s
      rw [dif_pos hex, hch]
    have hδ_inj : Function.Injective δ_coord := by
      intro s₁ s₂ hs
      have h0 := congrFun hs i0
      let t0 : Fin q := ⟨0, hq.pos⟩
      have ht0 : (σ ^ (t0 : ℕ)) i0 = i0 := rfl
      rw [← ht0, hδ_coord_at s₁ t0, hδ_coord_at s₂ t0] at h0
      exact h0
    have hα_δ : ∀ s : S, α (δ_coord s) = δ_coord s := by
      intro s; ext i
      change φ i (δ_coord s (σ⁻¹ i)) = δ_coord s i
      by_cases hi : ∃ t : Fin q, (σ ^ (t : ℕ)) i0 = i
      · obtain ⟨t, rfl⟩ := hi
        by_cases ht0 : (t : ℕ) = 0
        · have ht_eq : (t : ℕ) = 0 := ht0
          let tprev : Fin q := ⟨q - 1, Nat.sub_lt hq.pos Nat.one_pos⟩
          have hprev : σ⁻¹ ((σ ^ (t : ℕ)) i0) = (σ ^ (tprev : ℕ)) i0 := by
            rw [ht_eq, pow_zero, Equiv.Perm.one_apply]
            apply σ.injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              ← Equiv.Perm.mul_apply, ← pow_succ']
            have hq1 : (tprev : ℕ) + 1 = q := Nat.sub_add_cancel hq.pos
            rw [hq1, hσ_q, Equiv.Perm.one_apply]
          rw [hprev, hδ_coord_at s tprev, hδ_coord_at s t]
          have hstep : φ ((σ ^ (t : ℕ)) i0) (iterAut (q - 1) i0 s) = iterAut q i0 s := by
            have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.pos).symm
            conv_rhs => rw [hq1]
            change φ ((σ ^ (t : ℕ)) i0) (iterAut (q - 1) i0 s) =
              φ ((σ ^ ((q - 1) + 1)) i0) (iterAut (q - 1) i0 s)
            rw [← hq1, hσ_q, Equiv.Perm.one_apply, ht_eq, pow_zero, Equiv.Perm.one_apply]
          change φ ((σ ^ (t : ℕ)) i0) (iterAut (q - 1) i0 s) = iterAut (t : ℕ) i0 s
          rw [hstep, hψ_q i0, ht_eq]; rfl
        · let tprev : Fin q := ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
          have ht1 : (tprev : ℕ) + 1 = (t : ℕ) :=
            Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
          have hprev : σ⁻¹ ((σ ^ (t : ℕ)) i0) = (σ ^ (tprev : ℕ)) i0 := by
            rw [← ht1, pow_succ', ← Equiv.Perm.mul_apply, ← mul_assoc, inv_mul_cancel, one_mul]
          rw [hprev, hδ_coord_at s tprev, hδ_coord_at s t]
          change φ ((σ ^ (t : ℕ)) i0) (iterAut (tprev : ℕ) i0 s) = iterAut (t : ℕ) i0 s
          conv_rhs => rw [← ht1]
          change φ ((σ ^ (t : ℕ)) i0) (iterAut (tprev : ℕ) i0 s) =
            φ ((σ ^ ((tprev : ℕ) + 1)) i0) (iterAut (tprev : ℕ) i0 s)
          rw [ht1]
      · have hσ_apply_inv : ∀ x : Fin k, σ (σ⁻¹ x) = x := fun x => by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have hprev_not : ¬ ∃ u : Fin q, (σ ^ (u : ℕ)) i0 = σ⁻¹ i := by
          rintro ⟨u, hu⟩; apply hi
          by_cases hu_last : (u : ℕ) + 1 = q
          · refine ⟨⟨0, hq.pos⟩, ?_⟩
            have h1 := congrArg σ hu
            rw [hσ_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', hu_last,
              hσ_q, Equiv.Perm.one_apply] at h1
            simpa using h1
          · refine ⟨⟨(u : ℕ) + 1, by omega⟩, ?_⟩
            have h1 := congrArg σ hu
            rw [hσ_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ'] at h1
            exact h1
        have h0_prev : δ_coord s (σ⁻¹ i) = 1 := dif_neg hprev_not
        have h0_cur : δ_coord s i = 1 := dif_neg hi
        rw [h0_prev, h0_cur, map_one]
    let δ : S →* Q := M.subtype.comp (e.toMonoidHom.comp δ_coord)
    refine ⟨δ, M.subtype_injective.comp (e.injective.comp hδ_inj), ?_⟩
    intro s
    refine ⟨(e (δ_coord s)).2, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h3 := hα_conj (δ_coord s)
    rw [hα_δ s] at h3
    exact (eq_mul_of_mul_inv_eq h3.symm).symm

end SinglePrimeAndRadical

/-- **Zhou–Gorshkov `{2,3,5}` theorem:** Every nontrivial finite group of `{2,3,5}`-order whose
conjugacy classes have pairwise distinct sizes is isomorphic to `S₃`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))

/-- **Single largest prime radical-quotient exclusion:** In a minimal counterexample `G` whose
largest prime divisor `p ≥ 7` divides `|G|` to exact exponent `1`, with solvable radical `R`
(`p ∤ |R|`, `G ⧸ R` radical-free), every element `y : G ⧸ R` of order `p` satisfies
`6 * p < |C_{G ⧸ R}(y)|`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
    (∀ r : ℕ, r.Prime → r ∣ Nat.card G → r ≤ p) →
    ∀ (R : Subgroup G) [R.Normal], Group.IsSolvable R → ¬ p ∣ Nat.card R →
    (∀ L : Subgroup (G ⧸ R), L.Normal → Group.IsSolvable L → L = ⊥) →
    ∀ y : G ⧸ R, orderOf y = p →
      6 * p < Nat.card (Subgroup.centralizer ({y} : Set (G ⧸ R)))

/-- **Repeated largest prime cutoff:** In a minimal counterexample `G` whose largest prime divisor
`p` satisfies `p ^ 2 ∣ |G|`, we have `p ≤ 7`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ Nat.card G →
    (∀ r : ℕ, r.Prime → r ∣ Nat.card G → r ≤ p) →
    p ≤ 7

/-- **Repeated-`7` four-prime centraliser lower bound:** In a minimal counterexample `G` of order
`2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` divisible by `49`, every element `g : G` has centraliser order
strictly greater than `24`. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c d : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) →
    49 ∣ Nat.card G →
    ∀ g : G, 24 < Nat.card (Subgroup.centralizer ({g} : Set G))

theorem main : H1 → H2 → H3 → H4 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1.H2 := by
  intro h1 h2 h3 h4
  suffices key : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] [Nontrivial G],
      Nat.card G = n → HasDistinctConjClassSizes G → Nonempty (G ≃* Equiv.Perm (Fin 3)) by
    intro G _ _ _ h _ _ _
    exact key (Nat.card G) G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro G _ _ _ hcard h
    have ih : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
        Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
        Nonempty (K ≃* Equiv.Perm (Fin 3)) := by
      intro K _ _ _ hlt hK
      exact ih_n (Nat.card K) (hcard ▸ hlt) K rfl hK
    have hgt1 : 1 < Nat.card G := Finite.one_lt_card
    have hPne : (Nat.card G).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr hgt1
    let p : ℕ := (Nat.card G).primeFactors.max' hPne
    have hp_mem : p ∈ (Nat.card G).primeFactors := Finset.max'_mem _ hPne
    obtain ⟨hp, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp_mem
    have hp_max : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r ≤ p := fun r hr hrd =>
      Finset.le_max' _ r (Nat.mem_primeFactors.mpr ⟨hr, hrd, Nat.card_pos.ne'⟩)
    by_cases hp5 : p ≤ 5
    · have hs3 : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c :=
        exists_pow_of_smooth_five _ ⟨Nat.card_pos, fun r hr hrd => (hp_max r hr hrd).trans hp5⟩
      exact h1 G h hs3
    · have hp7 : 7 ≤ p := by
        by_contra hlt7
        have hp6 : p = 6 := by omega
        rw [hp6] at hp
        exact absurd hp (by decide)
      by_cases hp_sq : p ^ 2 ∣ Nat.card G
      · have hle7 : p ≤ 7 := h3 G h ih p hp hp_sq hp_max
        have hp_eq7 : p = 7 := le_antisymm hle7 hp7
        have h49 : 49 ∣ Nat.card G := by simpa [hp_eq7] using hp_sq
        have hsm7 : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r ≤ 7 :=
          fun r hr hrd => hp_eq7 ▸ hp_max r hr hrd
        have hs4 : ∃ a b c d : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
          exists_pow_of_smooth_seven _ ⟨Nat.card_pos, hsm7⟩
        obtain ⟨g, hg24⟩ := exists_card_centralizer_le_twenty_four h hsm7
        have hgt24 := h4 G h ih hs4 h49 g
        omega
      · obtain ⟨R, hRnorm, hRsolv, hQrad⟩ := exists_normal_solvable_radical G
        have _ : R.Normal := hRnorm
        have hnot_pR : ¬ p ∣ Nat.card R :=
          not_prime_dvd_card_solvable_normal_of_not_sq_dvd h hp (by omega) hp_sq R hRsolv
        obtain ⟨y, hy_ord, hy_le⟩ :=
          exists_quotient_orderOf_eq_prime_and_card_centralizer_le_six_mul
            h ih hp hp_dvd hp_sq R hnot_pR
        have hy_gt := h2 G h ih p hp hp7 hp_dvd hp_sq hp_max R hRsolv hnot_pR hQrad y hy_ord
        omega

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1
