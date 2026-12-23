import JSP1012.Defs
import JSP1012.Tower
import JSP1012.MinkowskiBox
import JSP1012.Sieve
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős Problem #1207 (`JSP-001012`)

Formalization of the proof by Sungchul Lee, Cosmin Pohoata, and Daniel G. Zhu,
*The Minkowski grid has robustly many repeated distances* (`arXiv:2607.05374`, 2026),
establishing a polynomial saving `P 2 n < n^(1 - c)` for the maximum guaranteed
size of an isosceles-free subset of any `n`-point planar set (including degenerate
equally spaced collinear triples).

We also combine this with the isometric embedding `ℝ^2 ↪ ℝ^d` (`d ≥ 2`) to obtain
`Erdos1207.P_le_P_two` and `Erdos1207.erdos_1207_all_dim`, covering both the exact
`FormalConjectures/ErdosProblems/1207.lean` statement (`d = 2`) and all higher
dimensions `d ≥ 2`.
-/

open Filter
open scoped Erdos1207 NumberField BigOperators
open NumberField

namespace Erdos1207

/-- Elementary constant check: `(1 / 34) * (5 / 3)^35 ≥ 2 * 255255`. -/
lemma const_sieve_ge : (2 * 255255 : ℝ) ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ 35 := by
  norm_num

/-- Every prime `p ≡ 1 (mod 4)` satisfies `p ≥ 5` and `2p / (p + 1) ≥ 5 / 3`. -/
lemma ratio_ge_five_thirds {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    (5 / 3 : ℝ) ≤ 2 * (p : ℝ) / ((p : ℝ) + 1) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hp5' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) + 1)]
  linarith

/-- For any base `B ≥ 2` and `n ≥ B^2`, there exists `i : ℕ` with
`B ^ (2 * 2^i) ≤ n < B ^ (4 * 2^i)`. -/
lemma exists_dyadic_band {B n : ℕ} (hB : 2 ≤ B) (hn : B ^ 2 ≤ n) :
    ∃ i : ℕ, B ^ (2 * 2 ^ i) ≤ n ∧ n < B ^ (4 * 2 ^ i) := by
  classical
  have hex : ∃ i : ℕ, n < B ^ (4 * 2 ^ i) := by
    refine ⟨n, ?_⟩
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (4 * 2 ^ n) := Nat.pow_le_pow_right (by norm_num) (by
            have : n < 2 ^ n := Nat.lt_two_pow_self
            omega)
      _ ≤ B ^ (4 * 2 ^ n) := Nat.pow_le_pow_left hB _
  let i₀ := Nat.find hex
  have hi₀ : n < B ^ (4 * 2 ^ i₀) := Nat.find_spec hex
  cases h : i₀ with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa using hn
    · simpa [h] using hi₀
  | succ j =>
    have hlt : j < i₀ := by omega
    have hmin : ¬ (n < B ^ (4 * 2 ^ j)) := Nat.find_min hex hlt
    have hle : B ^ (4 * 2 ^ j) ≤ n := Nat.le_of_not_lt hmin
    refine ⟨j + 1, ?_, ?_⟩
    · have heq : 2 * 2 ^ (j + 1) = 4 * 2 ^ j := by rw [pow_succ]; ring
      rwa [heq]
    · simpa [h] using hi₀

lemma single_le_prod_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ ∏ x ∈ s, f x := by
  rw [← Finset.mul_prod_erase s f ha]
  have hpos : 0 < ∏ x ∈ s.erase a, f x :=
    Finset.prod_pos fun x hx => hf x (Finset.mem_of_mem_erase hx)
  exact Nat.le_mul_of_pos_right _ hpos

lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    have hft : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx))) hft hga

/-- **Erdős Problem #1207** (verbatim `FormalConjectures/ErdosProblems/1207.lean` statement):
There exists `c > 0` such that eventually `P 2 n < n ^ (1 - c)`. -/
theorem erdos_1207 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (P 2 n : ℝ) < (n : ℝ) ^ (1 - c) := by
  classical
  obtain ⟨Qset, hQ_inf, hQ_prop, hTower⟩ := prop_tower_pow_two
  -- Keep `k` opaque so Lean never unfolds `Finset.univ : Finset (Fin 35)`
  have hk_exists : ∃ k : ℕ, 1 ≤ k ∧ (2 * 255255 : ℝ) ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ k :=
    ⟨35, by norm_num, const_sieve_ge⟩
  obtain ⟨k, hk_pos, hk_bound⟩ := hk_exists
  -- Choose `k` distinct primes in `Qset`
  have hp_exists : ∃ p : Fin k → ℕ,
      (∀ r, p r ∈ Qset) ∧ (∀ r, (p r).Prime) ∧ (∀ r, p r % 4 = 1) ∧ Function.Injective p := by
    obtain ⟨Pfin, hPfin_sub, hPfin_card⟩ := hQ_inf.exists_subset_card_eq k
    let eFin : Fin k ≃ Pfin := Fintype.equivOfCardEq (by simp [hPfin_card])
    exact ⟨fun r => (eFin r).1,
      fun r => hPfin_sub (eFin r).2,
      fun r => (hQ_prop _ (hPfin_sub (eFin r).2)).1,
      fun r => (hQ_prop _ (hPfin_sub (eFin r).2)).2,
      fun a b hab => eFin.injective (Subtype.ext hab)⟩
  obtain ⟨p, hp_memQ, hp_prime, hp_mod4, hp_inj⟩ := hp_exists
  set Q : ℕ := ∏ r : Fin k, p r with hQ_def
  have hQ_ge_5 : 5 ≤ Q := by
    let r₀ : Fin k := ⟨0, hk_pos⟩
    have h0 : 5 ≤ p r₀ := by
      have := (hp_prime r₀).two_le
      have := hp_mod4 r₀
      omega
    exact h0.trans (single_le_prod_nat Finset.univ p (fun r _ => (hp_prime r).one_le)
      (Finset.mem_univ r₀))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hprod_ge : (2 * 255255 : ℝ) ≤
      (1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) := by
    calc (2 * 255255 : ℝ)
        ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ k := hk_bound
      _ = (1 / 34 : ℝ) * ∏ _r : Fin k, (5 / 3 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (prod_le_prod_nonneg Finset.univ (fun _ => (5 / 3 : ℝ))
                (fun r => 2 * (p r : ℝ) / ((p r : ℝ) + 1))
                (fun _ _ => by norm_num)
                (fun r _ => ratio_ge_five_thirds (hp_prime r) (hp_mod4 r)))
              (by norm_num)
  -- Define `M = (10 * Q)^4` and exponent `c = min (1/4) (log 2 / (2 * log M))`
  set B : ℕ := 10 * Q with hB_def
  have hB_ge_2 : 2 ≤ B := by omega
  set M : ℝ := (B : ℝ) ^ 4 with hM_def
  have hM_gt_1 : 1 < M := by
    have : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
    exact one_lt_pow₀ this (by norm_num)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt_1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (1 / 4 : ℝ) (Real.log 2 / (2 * Real.log M)) with hc_def
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_left _ _
  have hc_le_log : 2 * c ≤ Real.log 2 / Real.log M := by
    have h := min_le_right (1 / 4 : ℝ) (Real.log 2 / (2 * Real.log M))
    have : 2 * (Real.log 2 / (2 * Real.log M)) = Real.log 2 / Real.log M := by ring
    linarith
  refine ⟨c, hc_pos, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨B ^ 2, ?_⟩
  intro n hn
  have hn_ge_2 : 2 ≤ n := by
    have : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge_2 2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  -- Pick dyadic scale `i` with `d = 2^i` and `B^(2d) ≤ n < B^(4d)`
  obtain ⟨i, hlo_nat, hhi_nat⟩ := exists_dyadic_band hB_ge_2 hn
  set d : ℕ := 2 ^ i with hd_def
  have hd_pos : 0 < d := pow_pos (by norm_num) i
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hlo : (B : ℝ) ^ (2 * d) ≤ (n : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (n : ℝ) < (B : ℝ) ^ (4 * d) := by exact_mod_cast hhi_nat
  have hhi_M : (n : ℝ) < M ^ d := by
    rwa [hM_def, ← pow_mul]
  -- Extract degree-`d` totally real field `K` from the tower
  obtain ⟨T⟩ := hTower i
  let K := T.K
  have hd_eq : Module.finrank ℚ K = d := T.finrank_eq
  -- Set `X = n^(1/(2d)) * √255255 ≥ 10 * Q ≥ Q`
  set X : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * d)) * Real.sqrt 255255 with hX_def
  have hX_ge_B : (B : ℝ) ≤ X := by
    have h1 : (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) := by
      calc (B : ℝ)
          = ((B : ℝ) ^ (2 * d)) ^ ((1 : ℝ) / (2 * d)) := by
              rw [← Real.rpow_natCast (B : ℝ) (2 * d), ← Real.rpow_mul (by positivity)]
              have hcancel : ((2 * d : ℕ) : ℝ) * ((1 : ℝ) / (2 * (d : ℝ))) = 1 := by
                push_cast; field_simp [hd_ne]
              rw [hcancel, Real.rpow_one]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) :=
              Real.rpow_le_rpow (by positivity) hlo (by positivity)
    have h2 : (1 : ℝ) ≤ Real.sqrt 255255 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc (B : ℝ) = (B : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) * Real.sqrt 255255 :=
            mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hX_ge_Q : (Q : ℝ) ≤ X := by
    calc (Q : ℝ) ≤ (B : ℝ) := by rw [hB_def]; push_cast; linarith
      _ ≤ X := hX_ge_B
  have hX_sq : X ^ 2 = (n : ℝ) ^ ((1 : ℝ) / d) * 255255 := by
    rw [hX_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255255),
      ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (2 * d))) 2,
      ← Real.rpow_mul hn_pos.le]
    congr 2
    push_cast
    field_simp [hd_ne]
  -- Box size lower bound: `n ≤ |B_K(X)|^2`
  have hbox_card_sq : n ≤ ((minkowskiBox K X) ×ˢ (minkowskiBox K X)).card := by
    have hlow := minkowski_box_lower K (by positivity : 0 ≤ X)
    rw [hd_eq] at hlow
    have hsqrt_discr : Real.sqrt |(NumberField.discr K : ℝ)| ≤ (Real.sqrt 255255) ^ d := by
      have hsq : (Real.sqrt 255255) ^ d = Real.sqrt ((255255 : ℝ) ^ d) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((255255 : ℝ) ^ (1 / 2 : ℝ)) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 255255),
          ← Real.rpow_natCast (255255 : ℝ) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 255255)]
        congr 1; ring
      rw [hsq]
      exact Real.sqrt_le_sqrt T.discr_le
    have hXd : X ^ d = Real.sqrt (n : ℝ) * (Real.sqrt 255255) ^ d := by
      rw [hX_def, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (2 * d))) d,
        ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
      congr 2
      field_simp [hd_ne]
    have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ ((minkowskiBox K X).card : ℝ) := by
      have hpos : 0 < (Real.sqrt 255255) ^ d := pow_pos (Real.sqrt_pos.mpr (by norm_num)) d
      have hmul : Real.sqrt (n : ℝ) * (Real.sqrt 255255) ^ d ≤
          ((minkowskiBox K X).card : ℝ) * (Real.sqrt 255255) ^ d := by
        rw [← hXd]
        exact hlow.trans (mul_le_mul_of_nonneg_left hsqrt_discr (Nat.cast_nonneg _))
      exact le_of_mul_le_mul_right hmul hpos
    have hsq_real : (n : ℝ) ≤ ((minkowskiBox K X).card : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        _ ≤ ((minkowskiBox K X).card : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_n_le 2
    rw [Finset.card_product, ← sq]
    exact_mod_cast hsq_real
  -- Choose an `n`-element subset `S_K ⊆ B_K(X)^2` and embed into `ℝ^2` via one real place
  obtain ⟨S_K, hS_K_sub, hS_K_card⟩ := Finset.exists_subset_card_eq hbox_card_sq
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ₀ : K →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀)
  let emb : (𝓞 K) × (𝓞 K) → ℝ^2 := fun ab => WithLp.toLp 2 ![σ₀ (ab.1 : K), σ₀ (ab.2 : K)]
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have h0 := congrArg (fun x : ℝ^2 => x.ofLp 0) hab
    have h1 := congrArg (fun x : ℝ^2 => x.ofLp 1) hab
    simp [emb] at h0 h1
    exact Prod.ext (NumberField.RingOfIntegers.ext (σ₀.injective h0))
      (NumberField.RingOfIntegers.ext (σ₀.injective h1))
  let S : Finset (ℝ^2) := S_K.image emb
  have hS_card : S.card = n := by rw [Finset.card_image_of_injective _ hemb_inj, hS_K_card]
  -- Enumerate the `d` completely split maximal ideals above each `p r`
  have hsplit_data : ∀ r : Fin k, ∃ (Pr : Fin d → Ideal (𝓞 K)),
      (∀ j, (Pr j).IsMaximal) ∧
      (∀ j, (p r : 𝓞 K) ∈ Pr j) ∧
      (Ideal.span {(p r : 𝓞 K)} = ∏ j : Fin d, Pr j) ∧
      (∀ j, Ideal.absNorm (Pr j) = p r) ∧
      Function.Injective Pr ∧
      (∀ j, Nonempty (ZMod (p r) ≃+* (𝓞 K ⧸ Pr j))) := by
    intro r
    obtain ⟨factors, hcard, hmem⟩ := T.split (p r) (hp_memQ r)
    obtain ⟨hspan, hnorm, hequiv, _⟩ :=
      split_prime_ideals_props (hp_prime r) factors (by rwa [hd_eq]) hmem
    let ef : Fin d ≃ factors := Fintype.equivOfCardEq (by simp [hcard, hd_def])
    let Pr : Fin d → Ideal (𝓞 K) := fun j => (ef j).1
    refine ⟨Pr, fun j => (hmem _ (ef j).2).1, fun j => (hmem _ (ef j).2).2, ?_,
      fun j => hnorm _ (ef j).2, fun a b hab => ef.injective (Subtype.ext hab),
      fun j => hequiv _ (ef j).2⟩
    rw [hspan, ← Finset.prod_coe_sort factors (fun x => x)]
    exact Fintype.prod_equiv ef.symm (fun x : factors => (x : Ideal (𝓞 K))) Pr
      (fun x => by simp [Pr])
  choose Pideal hP_max hP_mem hP_span hP_norm hP_inj hP_equiv_ne using hsplit_data
  let hP_equiv : ∀ r j, ZMod (p r) ≃+* (𝓞 K ⧸ Pideal r j) := fun r j => (hP_equiv_ne r j).some
  -- Bound every isosceles-free subset `A' ⊆ S` by `⌊n^(1 - 2*c)⌋`
  have hA'_bound : ∀ A' ⊆ S, IsIsoscelesFreeSet (A' : Set (ℝ^2)) →
      (A'.card : ℝ) ≤ (n : ℝ) ^ (1 - 2 * c) := by
    intro A' hA'S hFree
    let A : Finset ((𝓞 K) × (𝓞 K)) := S_K.filter (fun ab => emb ab ∈ A')
    have hA_sub : A ⊆ minkowskiBox K X ×ˢ minkowskiBox K X :=
      (Finset.filter_subset _ S_K).trans hS_K_sub
    have hA_card : A.card = A'.card := by
      have himg : A.image emb = A' := by
        ext y
        constructor
        · intro hy
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hab).2
        · intro hy
          obtain ⟨ab, habS, rfl⟩ := Finset.mem_image.mp (hA'S hy)
          exact Finset.mem_image.mpr ⟨ab, Finset.mem_filter.mpr ⟨habS, hy⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hemb_inj]
    rw [← hA_card]
    by_cases hsmall : (A.card : ℝ) < 2 * (Q : ℝ) ^ d
    · -- Case 1: `|A| < 2 * Q^d ≤ (10 * Q)^d ≤ n^(1/2) ≤ n^(1 - 2*c)`
      have h2Q_le : 2 * (Q : ℝ) ^ d ≤ (B : ℝ) ^ d := by
        calc 2 * (Q : ℝ) ^ d
            ≤ (10 : ℝ) ^ d * (Q : ℝ) ^ d := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have : (10 : ℝ) ^ 1 ≤ (10 : ℝ) ^ d :=
                  pow_le_pow_right₀ (by norm_num) hd_pos
                linarith
          _ = (B : ℝ) ^ d := by rw [← mul_pow, hB_def]; push_cast; rfl
      have hBd_le : (B : ℝ) ^ d ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc (B : ℝ) ^ d
            = ((B : ℝ) ^ (2 * d)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast (B : ℝ) (2 * d), ← Real.rpow_mul (by positivity)]
                rw [← Real.rpow_natCast (B : ℝ) d]
                congr 1; push_cast; ring
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hlo (by norm_num)
      have hhalf_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * c) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt_1.le (by linarith)
      exact hsmall.le.trans (h2Q_le.trans (hBd_le.trans hhalf_le))
    · -- Case 2: `|A| ≥ 2 * Q^d`, apply Lemma 6 (`lem_sieve`)
      push Not at hsmall
      obtain ⟨lam, hlam⟩ := lem_sieve hd_eq p hp_prime hp_mod4 hp_inj
        Pideal hP_max hP_mem hP_span hP_norm hP_inj hP_equiv
        (by simpa [hQ_def, Nat.cast_prod] using hX_ge_Q) A hA_sub
        (by simpa [hQ_def, Nat.cast_prod] using hsmall)
      let Tlam := A.offDiag.filter (fun ab => qDist ab = lam)
      have hbase_ge : (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d) ≤
          (1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) := by
        have hlhs : (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d) =
            (2 * 255255 : ℝ) / X ^ 2 := by
          rw [hX_sq]
          have : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hn_pos _
          field_simp [this.ne']
        rw [hlhs, show (1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) =
          ((1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) / X ^ 2 by ring]
        exact div_le_div_of_nonneg_right hprod_ge (sq_nonneg X)
      have hpow_ge : (2 : ℝ) ^ d / (n : ℝ) ≤
          ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d := by
        calc (2 : ℝ) ^ d / (n : ℝ)
            = ((2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d)) ^ d := by
                rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / d)) d,
                  ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one]
          _ ≤ ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d :=
                pow_le_pow_left₀ (by positivity) hbase_ge d
      have hTlam_ge : (A.card : ℝ) ^ 2 * ((2 : ℝ) ^ d / (n : ℝ)) ≤ (Tlam.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg _)).trans hlam
      -- Bound `Tlam.card ≤ A'.card = A.card` via `card_const_dist_le_card_of_isIsoscelesFree`
      let Timg : Finset (ℝ^2 × ℝ^2) := Tlam.image (fun ab => (emb ab.1, emb ab.2))
      have hTimg_sub : Timg ⊆ A'.offDiag := by
        intro pq hpq
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hpq
        have h := Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1
        rw [Finset.mem_offDiag]
        exact ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2.1).2, hemb_inj.ne h.2.2⟩
      have hTimg_dist : ∀ pq ∈ Timg, dist pq.1 pq.2 = Real.sqrt (σ₀ (lam : K)) := by
        intro pq hpq
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hpq
        have hqeq : qDist ab = lam := (Finset.mem_filter.mp hab).2
        have hsq : dist (emb ab.1) (emb ab.2) ^ 2 = σ₀ (lam : K) := by
          rw [dist_sq_eq_coords, ← hqeq]
          simp [emb, qDist, map_add, map_sub, map_pow]
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      have hTlam_le : (Tlam.card : ℝ) ≤ (A.card : ℝ) := by
        have hnat : Tlam.card ≤ A.card := by
          rw [hA_card]
          have hemb2_inj : Function.Injective (fun ab : ((𝓞 K) × (𝓞 K)) × ((𝓞 K) × (𝓞 K)) =>
              (emb ab.1, emb ab.2)) :=
            fun a b h => Prod.ext (hemb_inj (congrArg Prod.fst h)) (hemb_inj (congrArg Prod.snd h))
          rw [← Finset.card_image_of_injective Tlam hemb2_inj]
          exact card_const_dist_le_card_of_isIsoscelesFree A' hFree Timg hTimg_sub
            (Real.sqrt (σ₀ (lam : K))) hTimg_dist
        exact_mod_cast hnat
      have hA_le_div : (A.card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d := by
        have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hsmall
        have hcomb : (A.card : ℝ) ^ 2 * ((2 : ℝ) ^ d / (n : ℝ)) ≤ (A.card : ℝ) :=
          hTlam_ge.trans hTlam_le
        have hmul : (A.card : ℝ) * ((2 : ℝ) ^ d / (n : ℝ)) ≤ 1 := by
          have : (A.card : ℝ) * ((A.card : ℝ) * ((2 : ℝ) ^ d / (n : ℝ))) ≤ (A.card : ℝ) * 1 := by
            simpa [sq, mul_assoc] using hcomb
          exact le_of_mul_le_mul_left this hA_pos
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
        calc (A.card : ℝ)
            = ((A.card : ℝ) * ((2 : ℝ) ^ d / (n : ℝ))) * ((n : ℝ) / (2 : ℝ) ^ d) := by
                field_simp [hn_pos.ne', h2d_pos.ne']
          _ ≤ 1 * ((n : ℝ) / (2 : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (n : ℝ) / (2 : ℝ) ^ d := one_mul _
      have h2d_ge : (n : ℝ) ^ (2 * c) ≤ (2 : ℝ) ^ d := by
        have hlog_lt : Real.log (n : ℝ) < (d : ℝ) * Real.log M := by
          have := Real.log_lt_log hn_pos hhi_M
          rwa [Real.log_pow] at this
        have hlog_le : 2 * c * Real.log (n : ℝ) ≤ (d : ℝ) * Real.log 2 := by
          calc 2 * c * Real.log (n : ℝ)
              ≤ (Real.log 2 / Real.log M) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hc_le_log (Real.log_nonneg hn_gt_1.le)
            _ ≤ (Real.log 2 / Real.log M) * ((d : ℝ) * Real.log M) :=
                  mul_le_mul_of_nonneg_left hlog_lt.le (by positivity)
            _ = (d : ℝ) * Real.log 2 := by field_simp [hlogM_pos.ne']
        have hexp := Real.exp_le_exp.mpr hlog_le
        have hlhs_exp : Real.exp (2 * c * Real.log (n : ℝ)) = (n : ℝ) ^ (2 * c) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        have hrhs_exp : Real.exp ((d : ℝ) * Real.log 2) = (2 : ℝ) ^ d := by
          rw [← Real.rpow_natCast (2 : ℝ) d, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_comm]
        rwa [hlhs_exp, hrhs_exp] at hexp
      have hdiv_le : (n : ℝ) / (2 : ℝ) ^ d ≤ (n : ℝ) ^ (1 - 2 * c) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) h2d_ge
      exact hA_le_div.trans hdiv_le
  -- Conclude `(P 2 n : ℝ) ≤ n^(1 - 2*c) < n^(1 - c)`
  let Bnat : ℕ := Nat.floor ((n : ℝ) ^ (1 - 2 * c))
  have hP_le : P 2 n ≤ Bnat :=
    P_le_of_witness S hS_card fun A' hA'S hFree =>
      Nat.le_floor (hA'_bound A' hA'S hFree)
  calc (P 2 n : ℝ)
      ≤ (Bnat : ℝ) := by exact_mod_cast hP_le
    _ ≤ (n : ℝ) ^ (1 - 2 * c) := Nat.floor_le (by positivity)
    _ < (n : ℝ) ^ (1 - c) := Real.rpow_lt_rpow_of_exponent_lt hn_gt_1 (by linarith)

/-- Higher-dimensional corollary: combining `erdos_1207` with the isometric embedding
`ℝ^2 ↪ ℝ^d` (`d ≥ 2`), there exists `c > 0` such that eventually `P d n < n ^ (1 - c)`
uniformly for all `d ≥ 2`. -/
theorem erdos_1207_all_dim :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 2 ≤ d → (P d n : ℝ) < (n : ℝ) ^ (1 - c) := by
  obtain ⟨c, hc, hev⟩ := erdos_1207
  refine ⟨c, hc, hev.mono fun n hn d hd => ?_⟩
  have hle : (P d n : ℝ) ≤ (P 2 n : ℝ) := by exact_mod_cast P_le_P_two hd n
  exact hle.trans_lt hn

end Erdos1207
