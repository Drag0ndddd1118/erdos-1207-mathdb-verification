import JSP1012.MinkowskiBox
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Ideal.Operations

/-!
# Number-field combinatorial sieve (Lemma 6 of Lee–Pohoata–Zhu, arXiv:2607.05374)

Given a totally real number field `K` of degree `d`, `k` distinct primes `p_r ≡ 1 (mod 4)`
that split completely in `K` into `d` distinct maximal ideals `P_{r,j}` with residue fields
`ZMod p_r`, let `Q = ∏_r p_r`. For `X ≥ Q` and any subset `A ⊆ B_K(X)^2` with `|A| ≥ 2 Q^d`,
there exists `lam ∈ 𝓞 K` such that the number of distinct ordered pairs `(a, b) ∈ A^2`
with `(a₁ - b₁)^2 + (a₂ - b₂)^2 = lam` is at least
`|A|^2 * ((1 / 34) / X^2 * ∏_r (2 p_r / (p_r + 1)))^d`.
-/

open scoped NumberField BigOperators
open NumberField

namespace Erdos1207

/-- Squared Euclidean distance on `(𝓞 K) × (𝓞 K)`. -/
def qDist {K : Type*} [Field K] [NumberField K] (ab : ((𝓞 K) × (𝓞 K)) × ((𝓞 K) × (𝓞 K))) : 𝓞 K :=
  (ab.1.1 - ab.2.1) ^ 2 + (ab.1.2 - ab.2.2) ^ 2

/-- For `a, b ∈ B_K(X)^2`, `qDist (a, b) ∈ B_K(8 * X^2)`. -/
lemma qDist_mem_minkowskiBox {K : Type*} [Field K] [NumberField K] {X : ℝ} (_hX : 0 ≤ X)
    {a b : (𝓞 K) × (𝓞 K)}
    (ha : a ∈ minkowskiBox K X ×ˢ minkowskiBox K X)
    (hb : b ∈ minkowskiBox K X ×ˢ minkowskiBox K X) :
    qDist (a, b) ∈ minkowskiBox K (8 * X ^ 2) := by
  rw [mem_minkowskiBox]
  intro w
  rw [Finset.mem_product, mem_minkowskiBox, mem_minkowskiBox] at ha hb
  have hx : w ((a.1 - b.1 : 𝓞 K) : K) ≤ 2 * X := by
    calc w ((a.1 - b.1 : 𝓞 K) : K)
        = w ((a.1 : K) - (b.1 : K)) := by simp
      _ ≤ w ((a.1 : K) - 0) + w (0 - (b.1 : K)) := AbsoluteValue.sub_le w.1 (a.1 : K) 0 (b.1 : K)
      _ = w (a.1 : K) + w (b.1 : K) := by
          rw [sub_zero, zero_sub]
          congr 1; exact AbsoluteValue.map_neg w.1 _
      _ ≤ X + X := add_le_add (ha.1 w) (hb.1 w)
      _ = 2 * X := by ring
  have hy : w ((a.2 - b.2 : 𝓞 K) : K) ≤ 2 * X := by
    calc w ((a.2 - b.2 : 𝓞 K) : K)
        = w ((a.2 : K) - (b.2 : K)) := by simp
      _ ≤ w ((a.2 : K) - 0) + w (0 - (b.2 : K)) := AbsoluteValue.sub_le w.1 (a.2 : K) 0 (b.2 : K)
      _ = w (a.2 : K) + w (b.2 : K) := by
          rw [sub_zero, zero_sub]
          congr 1; exact AbsoluteValue.map_neg w.1 _
      _ ≤ X + X := add_le_add (ha.2 w) (hb.2 w)
      _ = 2 * X := by ring
  calc w ((qDist (a, b) : 𝓞 K) : K)
      = w (((a.1 - b.1 : 𝓞 K) : K) ^ 2 + ((a.2 - b.2 : 𝓞 K) : K) ^ 2) := by
          simp [qDist]
    _ ≤ w (((a.1 - b.1 : 𝓞 K) : K) ^ 2) + w (((a.2 - b.2 : 𝓞 K) : K) ^ 2) :=
          AbsoluteValue.add_le w.1 _ _
    _ = w ((a.1 - b.1 : 𝓞 K) : K) ^ 2 + w ((a.2 - b.2 : 𝓞 K) : K) ^ 2 := by
          simp [map_pow]
    _ ≤ (2 * X) ^ 2 + (2 * X) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) hx 2)
            (pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) hy 2)
    _ = 8 * X ^ 2 := by ring

/-- Algebraic identity for the combinatorial sieve:
`∑_{J ⊆ univ} 1 / ∏_{idx ∈ J} a idx = ∏_{idx ∈ univ} (1 + 1 / a idx)`. -/
lemma sum_powerset_inv_prod {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ) :
    ∑ J : Finset α, (1 : ℝ) / ∏ idx ∈ J, a idx =
      ∏ idx : α, (1 + 1 / a idx) := by
  have h := Finset.prod_add (s := (Finset.univ : Finset α))
    (f := fun idx => 1 / a idx) (g := fun _ => (1 : ℝ))
  have hcomm : (∏ idx : α, (1 + 1 / a idx)) = ∏ idx : α, (1 / a idx + 1) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, h]
  have hbij : (Finset.univ : Finset α).powerset = Finset.univ := by
    ext J; simp
  rw [hbij]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_div_distrib, Finset.prod_const_one]

open scoped Classical in
/-- Lemma 6 of Lee–Pohoata–Zhu (arXiv:2607.05374):
explicit constant `c = 1 / 34`. -/
theorem lem_sieve {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {k d : ℕ} (hd : Module.finrank ℚ K = d)
    (p : Fin k → ℕ)
    (hp_prime : ∀ r : Fin k, (p r).Prime)
    (hp_mod4 : ∀ r : Fin k, p r % 4 = 1)
    (hp_inj : Function.Injective p)
    (P : Fin k → Fin d → Ideal (𝓞 K))
    (hP_max : ∀ r j, (P r j).IsMaximal)
    (hP_mem : ∀ r j, (p r : 𝓞 K) ∈ P r j)
    (hP_span : ∀ r, Ideal.span {(p r : 𝓞 K)} = ∏ j : Fin d, P r j)
    (hP_norm : ∀ r j, Ideal.absNorm (P r j) = p r)
    (hP_inj : ∀ r, Function.Injective (P r))
    (hP_equiv : ∀ r j, ZMod (p r) ≃+* (𝓞 K ⧸ P r j))
    {X : ℝ} (hX : (∏ r : Fin k, p r : ℝ) ≤ X)
    (A : Finset ((𝓞 K) × (𝓞 K)))
    (hA_sub : A ⊆ minkowskiBox K X ×ˢ minkowskiBox K X)
    (hA_card : 2 * (∏ r : Fin k, p r : ℝ) ^ d ≤ (A.card : ℝ)) :
    ∃ lam : 𝓞 K,
      (A.card : ℝ) ^ 2 *
        ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d ≤
        ((A.offDiag.filter (fun ab => qDist ab = lam)).card : ℝ) := by
  classical
  set Q : ℕ := ∏ r : Fin k, p r with hQ_def
  have hQ_pos_nat : 0 < Q := Finset.prod_pos fun r _ => (hp_prime r).pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos_nat
  have hX_Q : (Q : ℝ) ≤ X := by rwa [hQ_def, Nat.cast_prod]
  have hX_nonneg : 0 ≤ X := hQ_pos.le.trans hX_Q
  have hA_card_Q : 2 * (Q : ℝ) ^ d ≤ (A.card : ℝ) := by rwa [hQ_def, Nat.cast_prod]
  have hd_pos : 0 < d := by rw [← hd]; exact Module.finrank_pos
  -- Step 1: pairwise coprimality of all ideals `P r j`
  have hP_pair_ne : ∀ (a b : Fin k × Fin d), a ≠ b → P a.1 a.2 ≠ P b.1 b.2 := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne heq
    by_cases hr : r₁ = r₂
    · subst hr
      exact hne (Prod.ext rfl (hP_inj r₁ heq))
    · have hp1_mem : (p r₁ : 𝓞 K) ∈ P r₁ j₁ := hP_mem r₁ j₁
      have hp2_mem : (p r₂ : 𝓞 K) ∈ P r₁ j₁ := heq ▸ hP_mem r₂ j₂
      have hcop_nat : Nat.Coprime (p r₁) (p r₂) :=
        (Nat.coprime_primes (hp_prime r₁) (hp_prime r₂)).mpr (fun h => hr (hp_inj h))
      obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr hcop_nat : IsCoprime (p r₁ : ℤ) (p r₂ : ℤ))
      have h1 : (1 : 𝓞 K) ∈ P r₁ j₁ := by
        have : (1 : 𝓞 K) = (u : 𝓞 K) * (p r₁ : 𝓞 K) + (v : 𝓞 K) * (p r₂ : 𝓞 K) := by
          exact_mod_cast huv.symm
        rw [this]
        exact (P r₁ j₁).add_mem ((P r₁ j₁).mul_mem_left _ hp1_mem)
          ((P r₁ j₁).mul_mem_left _ hp2_mem)
      exact (hP_max r₁ j₁).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hP_coprime : (Set.univ : Set (Fin k × Fin d)).Pairwise
      (fun a b => IsCoprime (P a.1 a.2) (P b.1 b.2)) := by
    intro a _ b _ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((hP_max a.1 a.2).coprime_of_ne (hP_max b.1 b.2) (hP_pair_ne a b hne))
  have hP_prod_eq_inf : ∀ s : Finset (Fin k × Fin d),
      (∏ idx ∈ s, P idx.1 idx.2) = ⨅ idx ∈ s, P idx.1 idx.2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.iInf_insert]
      have hcop : IsCoprime (P a.1 a.2) (∏ idx ∈ t, P idx.1 idx.2) :=
        IsCoprime.prod_right fun b hb =>
          hP_coprime (Set.mem_univ a) (Set.mem_univ b) (fun h => ha (h ▸ hb))
      rw [← ih, Ideal.mul_eq_inf_of_isCoprime hcop]
  have hQ_span : Ideal.span {(Q : 𝓞 K)} = ∏ idx : Fin k × Fin d, P idx.1 idx.2 := by
    have hprod_span : Ideal.span {(Q : 𝓞 K)} = ∏ r : Fin k, Ideal.span {(p r : 𝓞 K)} := by
      rw [hQ_def, Nat.cast_prod]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
          Ideal.span_singleton_mul_span_singleton]
    rw [hprod_span]
    simp_rw [hP_span]
    exact (Fintype.prod_prod_type (fun idx : Fin k × Fin d => P idx.1 idx.2)).symm
  -- Step 2: choose square roots `ι r` of `-1` mod `p r`
  have h_iota_ex : ∀ r : Fin k, ∃ ι : ZMod (p r), ι ^ 2 = -1 := by
    intro r
    have : Fact (p r).Prime := ⟨hp_prime r⟩
    have hne3 : p r % 4 ≠ 3 := by rw [hp_mod4 r]; norm_num
    obtain ⟨ι, hι⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hne3
    exact ⟨ι, by rw [sq]; exact hι.symm⟩
  choose ι hι using h_iota_ex
  -- Projection `𝓞 K →+* ZMod (p r)` at `(r, j)`
  let π : ∀ r : Fin k, Fin d → (𝓞 K →+* ZMod (p r)) := fun r j =>
    (hP_equiv r j).symm.toRingHom.comp (Ideal.Quotient.mk (P r j))
  have hπ_zero_iff : ∀ r j (x : 𝓞 K), π r j x = 0 ↔ x ∈ P r j := by
    intro r j x
    change (hP_equiv r j).symm (Ideal.Quotient.mk (P r j) x) = 0 ↔ x ∈ P r j
    rw [map_eq_zero_iff _ (hP_equiv r j).symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  -- Step 3: for each sign vector `ε : Fin k × Fin d → Bool`, define `φ ε` and `S ε`
  let sgn : Bool → ℤ := fun b => if b then 1 else -1
  let Tgt := ∀ r : Fin k, Fin d → ZMod (p r)
  have : ∀ r : Fin k, Fintype (ZMod (p r)) := fun r =>
    letI : NeZero (p r) := ⟨(hp_prime r).ne_zero⟩
    inferInstance
  have hcard_Tgt : Fintype.card Tgt = Q ^ d := by
    have h1 : Fintype.card Tgt = ∏ r : Fin k, Fintype.card (Fin d → ZMod (p r)) :=
      Fintype.card_pi
    rw [h1]
    simp_rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ∀ r : Fin k, Fintype.card (ZMod (p r)) = p r := fun r => by
      let : NeZero (p r) := ⟨(hp_prime r).ne_zero⟩
      exact ZMod.card (p r)
    simp_rw [h2]
    rw [hQ_def, Finset.prod_pow]
  let φ : (Fin k × Fin d → Bool) → ((𝓞 K) × (𝓞 K)) → Tgt := fun ε ab r j =>
    π r j ab.1 - (sgn (ε (r, j)) : ZMod (p r)) * ι r * π r j ab.2
  let S : (Fin k × Fin d → Bool) → Finset (((𝓞 K) × (𝓞 K)) × ((𝓞 K) × (𝓞 K))) := fun ε =>
    A.offDiag.filter (fun ab => φ ε ab.1 = φ ε ab.2)
  -- Cauchy–Schwarz lower bound on each `(S ε).card`
  have hS_card_ge : ∀ ε : Fin k × Fin d → Bool,
      (A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d) ≤ ((S ε).card : ℝ) := by
    intro ε
    let cnt : Tgt → ℕ := fun t => (A.filter (fun a => φ ε a = t)).card
    have hsum_cnt : ∑ t : Tgt, (cnt t : ℝ) = (A.card : ℝ) := by
      have hnat : ∑ t : Tgt, cnt t = A.card := by
        simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
          (f := φ ε) (s := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      exact_mod_cast hnat
    have hsum_sq_eq : ∑ t : Tgt, (cnt t : ℝ) * ((cnt t : ℝ) - 1) = ((S ε).card : ℝ) := by
      have hnat : ∑ t : Tgt, cnt t * (cnt t - 1) = (S ε).card := by
        have hpart : (S ε).card = ∑ t : Tgt, ((S ε).filter (fun ab => φ ε ab.1 = t)).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        rw [hpart]
        refine Finset.sum_congr rfl fun t _ => ?_
        have heq_set : (S ε).filter (fun ab => φ ε ab.1 = t) =
            (A.filter (fun a => φ ε a = t)).offDiag := by
          ext ⟨a, b⟩
          simp only [S, Finset.mem_filter, Finset.mem_offDiag]
          constructor
          · rintro ⟨⟨⟨ha, hb, hne⟩, hφ⟩, ht⟩
            exact ⟨⟨ha, ht⟩, ⟨hb, hφ.symm.trans ht⟩, hne⟩
          · rintro ⟨⟨ha, hta⟩, ⟨hb, htb⟩, hne⟩
            exact ⟨⟨⟨ha, hb, hne⟩, hta.trans htb.symm⟩, hta⟩
        rw [heq_set, Finset.offDiag_card]
        change cnt t * (cnt t - 1) = cnt t * cnt t - cnt t
        rw [Nat.mul_sub_left_distrib, mul_one]
      calc ∑ t : Tgt, (cnt t : ℝ) * ((cnt t : ℝ) - 1)
          = ∑ t : Tgt, ((cnt t * (cnt t - 1) : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              cases h : cnt t with
              | zero => simp
              | succ m => push_cast; ring
        _ = ((∑ t : Tgt, cnt t * (cnt t - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ = ((S ε).card : ℝ) := by exact_mod_cast hnat
    have hCS : (A.card : ℝ) ^ 2 ≤ (Q : ℝ) ^ d * ∑ t : Tgt, (cnt t : ℝ) ^ 2 := by
      rw [← hsum_cnt]
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Tgt))
        (f := fun t => (cnt t : ℝ))
      have hcard_cast : ((Finset.univ : Finset Tgt).card : ℝ) = (Q : ℝ) ^ d := by
        rw [Finset.card_univ, hcard_Tgt]
        push_cast; rfl
      rwa [hcard_cast] at h
    have hQd_pos : (0 : ℝ) < (Q : ℝ) ^ d := pow_pos hQ_pos d
    have h1 : (A.card : ℝ) ^ 2 / (Q : ℝ) ^ d - (A.card : ℝ) ≤ ((S ε).card : ℝ) := by
      rw [← hsum_sq_eq]
      have hsplit : ∑ t : Tgt, (cnt t : ℝ) * ((cnt t : ℝ) - 1) =
          (∑ t : Tgt, (cnt t : ℝ) ^ 2) - ∑ t : Tgt, (cnt t : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsplit, hsum_cnt]
      have : (A.card : ℝ) ^ 2 / (Q : ℝ) ^ d ≤ ∑ t : Tgt, (cnt t : ℝ) ^ 2 :=
        (div_le_iff₀' hQd_pos).mpr hCS
      linarith
    have h2 : (A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d) ≤ (A.card : ℝ) ^ 2 / (Q : ℝ) ^ d - (A.card : ℝ) := by
      have hA_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hdiv_ge : (A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d) ≤ (A.card : ℝ) ^ 2 / (Q : ℝ) ^ d - (A.card : ℝ) ↔
          (A.card : ℝ) * (2 * (Q : ℝ) ^ d) ≤ (A.card : ℝ) ^ 2 := by
        field_simp [hQd_pos.ne']
        constructor <;> intro h <;> linarith
      rw [hdiv_ge]
      calc (A.card : ℝ) * (2 * (Q : ℝ) ^ d)
          ≤ (A.card : ℝ) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA_card_Q hA_nonneg
        _ = (A.card : ℝ) ^ 2 := (sq _).symm
    exact h2.trans h1
  -- Step 4: membership in `S ε` implies `qDist ∈ (Q)` and double-hit implies `qDist ∈ P_{r,j}^2`
  have hS_div_P : ∀ ε ab, ab ∈ S ε → ∀ r j, qDist ab ∈ P r j := by
    intro ε ab hab r j
    have hφ := congrFun (congrFun (Finset.mem_filter.mp hab).2 r) j
    have hsub : π r j (ab.1.1 - ab.2.1) = (sgn (ε (r, j)) : ZMod (p r)) * ι r * π r j (ab.1.2 - ab.2.2) := by
      simp only [φ, map_sub] at hφ ⊢
      linear_combination hφ
    have hq_zero : π r j (qDist ab) = 0 := by
      simp only [qDist, map_add, map_pow, hsub]
      have hsgn_sq : ((sgn (ε (r, j)) : ZMod (p r)) ^ 2) = 1 := by
        cases ε (r, j) <;> simp [sgn]
      calc ((sgn (ε (r, j)) : ZMod (p r)) * ι r * π r j (ab.1.2 - ab.2.2)) ^ 2 +
              π r j (ab.1.2 - ab.2.2) ^ 2
          = ((sgn (ε (r, j)) : ZMod (p r)) ^ 2 * ι r ^ 2 + 1) * π r j (ab.1.2 - ab.2.2) ^ 2 := by ring
        _ = (1 * (-1) + 1) * π r j (ab.1.2 - ab.2.2) ^ 2 := by rw [hsgn_sq, hι r]
        _ = 0 := by ring
    exact (hπ_zero_iff r j _).mp hq_zero
  have hS_div_Q : ∀ ε ab, ab ∈ S ε → qDist ab ∈ Ideal.span {(Q : 𝓞 K)} := by
    intro ε ab hab
    rw [hQ_span, hP_prod_eq_inf]
    simp only [Ideal.mem_iInf]
    intro idx _
    exact hS_div_P ε ab hab idx.1 idx.2
  have hS_double_sq : ∀ ε₁ ε₂ ab, ab ∈ S ε₁ → ab ∈ S ε₂ →
      ∀ r j, ε₁ (r, j) ≠ ε₂ (r, j) → qDist ab ∈ (P r j) ^ 2 := by
    intro ε₁ ε₂ ab h₁ h₂ r j hne
    have hφ₁ := congrFun (congrFun (Finset.mem_filter.mp h₁).2 r) j
    have hφ₂ := congrFun (congrFun (Finset.mem_filter.mp h₂).2 r) j
    have hsub₁ : π r j (ab.1.1 - ab.2.1) = (sgn (ε₁ (r, j)) : ZMod (p r)) * ι r * π r j (ab.1.2 - ab.2.2) := by
      simp only [φ, map_sub] at hφ₁ ⊢; linear_combination hφ₁
    have hsub₂ : π r j (ab.1.1 - ab.2.1) = (sgn (ε₂ (r, j)) : ZMod (p r)) * ι r * π r j (ab.1.2 - ab.2.2) := by
      simp only [φ, map_sub] at hφ₂ ⊢; linear_combination hφ₂
    have : Fact (p r).Prime := ⟨hp_prime r⟩
    have h2_ne : (2 : ZMod (p r)) ≠ 0 := by
      intro h0
      have hdvd : p r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p r)).mp (by simpa using h0)
      have hle2 : p r ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hm4 : p r % 4 = 1 := hp_mod4 r
      have hge2 : 2 ≤ p r := (hp_prime r).two_le
      omega
    have hι_ne : ι r ≠ 0 := by
      intro h0
      have := hι r
      rw [h0, zero_pow two_ne_zero] at this
      have h10 : (1 : ZMod (p r)) = 0 := neg_eq_zero.mp this.symm
      exact one_ne_zero h10
    have hdiff : ((sgn (ε₁ (r, j)) : ZMod (p r)) - (sgn (ε₂ (r, j)) : ZMod (p r))) * ι r *
        π r j (ab.1.2 - ab.2.2) = 0 := by
      linear_combination hsub₂ - hsub₁
    have hsgn_ne : ((sgn (ε₁ (r, j)) : ZMod (p r)) - (sgn (ε₂ (r, j)) : ZMod (p r))) ≠ 0 := by
      cases hε₁ : ε₁ (r, j) <;> cases hε₂ : ε₂ (r, j)
      · exact (hne (hε₁.trans hε₂.symm)).elim
      · simpa [sgn, show (-1 : ZMod (p r)) - 1 = -(2 : ZMod (p r)) by ring] using neg_ne_zero.mpr h2_ne
      · simpa [sgn, show (1 : ZMod (p r)) - (-1) = (2 : ZMod (p r)) by ring] using h2_ne
      · exact (hne (hε₁.trans hε₂.symm)).elim
    have hy0 : π r j (ab.1.2 - ab.2.2) = 0 := by
      have hmul : (((sgn (ε₁ (r, j)) : ZMod (p r)) - (sgn (ε₂ (r, j)) : ZMod (p r))) * ι r) *
          π r j (ab.1.2 - ab.2.2) = 0 := by simpa [mul_assoc] using hdiff
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsgn_ne hι_ne)
    have hx0 : π r j (ab.1.1 - ab.2.1) = 0 := by rw [hsub₁, hy0, mul_zero]
    have hx_mem : ab.1.1 - ab.2.1 ∈ P r j := (hπ_zero_iff r j _).mp hx0
    have hy_mem : ab.1.2 - ab.2.2 ∈ P r j := (hπ_zero_iff r j _).mp hy0
    change (ab.1.1 - ab.2.1) ^ 2 + (ab.1.2 - ab.2.2) ^ 2 ∈ (P r j) ^ 2
    rw [sq, sq, sq]
    exact (P r j * P r j).add_mem (Ideal.mul_mem_mul hx_mem hx_mem) (Ideal.mul_mem_mul hy_mem hy_mem)
  -- Define `W r₀` = set of `(r, j)` with `r₀ ∈ P_{r,j}^2`
  let W : 𝓞 K → Finset (Fin k × Fin d) := fun r₀ =>
    Finset.univ.filter (fun idx : Fin k × Fin d => r₀ ∈ (P idx.1 idx.2) ^ 2)
  have hfiber_eps_le : ∀ ab ∈ A.offDiag,
      ((Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)).card) ≤
      2 ^ (W (qDist ab)).card := by
    intro ab _
    let E := Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)
    by_cases hE : E.Nonempty
    · obtain ⟨ε₀, hε₀⟩ := hE
      have hS0 : ab ∈ S ε₀ := (Finset.mem_filter.mp hε₀).2
      let proj : (Fin k × Fin d → Bool) → (W (qDist ab) → Bool) := fun ε idx => ε idx.1
      have hinj : Set.InjOn proj (E : Set (Fin k × Fin d → Bool)) := by
        intro ε₁ hε₁ ε₂ hε₂ heq
        funext idx
        by_contra hne
        have hsq : qDist ab ∈ (P idx.1 idx.2) ^ 2 :=
          hS_double_sq ε₁ ε₂ ab (Finset.mem_filter.mp hε₁).2 (Finset.mem_filter.mp hε₂).2
            idx.1 idx.2 hne
        have hmemW : idx ∈ W (qDist ab) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩
        exact hne (congrFun heq ⟨idx, hmemW⟩)
      calc (Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)).card
          = (E.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (W (qDist ab) → Bool) := Finset.card_le_univ _
        _ = 2 ^ (W (qDist ab)).card := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    · have hE0 : (Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hE
      rw [hE0]
      exact Nat.zero_le _
  -- Step 5: upper bound the sum over `r₀ ∈ Q * 𝓞 K ∩ B_K(8 * X^2)` of `2^(W r₀).card`
  let Qbox : Finset (𝓞 K) := (minkowskiBox K (8 * X ^ 2)).filter (· ∈ Ideal.span {(Q : 𝓞 K)})
  have hpow2_eq_sum : ∀ r₀ : 𝓞 K,
      (2 ^ (W r₀).card : ℕ) =
      ∑ J : Finset (Fin k × Fin d), if J ⊆ W r₀ then 1 else 0 := by
    intro r₀
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter (fun J : Finset (Fin k × Fin d) => J ⊆ W r₀)) =
        (W r₀).powerset := by
      ext J; simp [Finset.mem_powerset]
    rw [hset, Finset.card_powerset, Nat.cast_id]
  have hmem_ideal_J : ∀ r₀ ∈ Ideal.span {(Q : 𝓞 K)}, ∀ J : Finset (Fin k × Fin d),
      J ⊆ W r₀ → r₀ ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2 := by
    intro r₀ hr₀ J hJ
    rw [hQ_span] at hr₀ ⊢
    let I_J : Ideal (𝓞 K) := ∏ idx : Fin k × Fin d, (P idx.1 idx.2) ^ (if idx ∈ J then 2 else 1)
    have hI_eq : (∏ idx : Fin k × Fin d, P idx.1 idx.2) * (∏ idx ∈ J, P idx.1 idx.2) = I_J := by
      dsimp only [I_J]
      have hsplit : (∏ idx : Fin k × Fin d, (P idx.1 idx.2) ^ (if idx ∈ J then 2 else 1)) =
          (∏ idx : Fin k × Fin d, P idx.1 idx.2) *
          (∏ idx : Fin k × Fin d, if idx ∈ J then P idx.1 idx.2 else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun idx _ => ?_
        by_cases h : idx ∈ J <;> simp [h, sq]
      rw [hsplit]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1
      ext idx; simp
    rw [hI_eq]
    have hpow_cop : (Set.univ : Set (Fin k × Fin d)).Pairwise
        (fun a b => IsCoprime ((P a.1 a.2) ^ (if a ∈ J then 2 else 1))
          ((P b.1 b.2) ^ (if b ∈ J then 2 else 1))) := by
      intro a _ b _ hne
      exact (hP_coprime (Set.mem_univ a) (Set.mem_univ b) hne).pow
    have hI_inf : I_J = ⨅ idx ∈ (Finset.univ : Finset (Fin k × Fin d)),
        (P idx.1 idx.2) ^ (if idx ∈ J then 2 else 1) := by
      dsimp only [I_J]
      induction (Finset.univ : Finset (Fin k × Fin d)) using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.iInf_insert]
        have hcop : IsCoprime ((P a.1 a.2) ^ (if a ∈ J then 2 else 1))
            (∏ idx ∈ t, (P idx.1 idx.2) ^ (if idx ∈ J then 2 else 1)) :=
          IsCoprime.prod_right fun b hb =>
            hpow_cop (Set.mem_univ a) (Set.mem_univ b) (fun h => ha (h ▸ hb))
        rw [← ih, Ideal.mul_eq_inf_of_isCoprime hcop]
    rw [hI_inf]
    simp only [Ideal.mem_iInf]
    intro idx _
    by_cases h : idx ∈ J
    · simp only [h, ↓reduceIte]
      exact (Finset.mem_filter.mp (hJ h)).2
    · simp only [h, ↓reduceIte, pow_one]
      rw [hP_prod_eq_inf] at hr₀
      exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr₀ idx) (Finset.mem_univ idx)
  have hsum_w_le :
      (∑ r₀ ∈ Qbox, (2 ^ (W r₀).card : ℝ)) ≤
      (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d := by
    have hswap : (∑ r₀ ∈ Qbox, (2 ^ (W r₀).card : ℝ)) ≤
        ∑ J : Finset (Fin k × Fin d),
          (((minkowskiBox K (8 * X ^ 2)).filter
            (· ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2)).card : ℝ) := by
      have hnat : ∑ r₀ ∈ Qbox, 2 ^ (W r₀).card ≤
          ∑ J : Finset (Fin k × Fin d),
            ((minkowskiBox K (8 * X ^ 2)).filter
              (· ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2)).card := by
        calc ∑ r₀ ∈ Qbox, 2 ^ (W r₀).card
            = ∑ r₀ ∈ Qbox, ∑ J : Finset (Fin k × Fin d), (if J ⊆ W r₀ then 1 else 0) :=
                Finset.sum_congr rfl fun r₀ _ => hpow2_eq_sum r₀
          _ = ∑ J : Finset (Fin k × Fin d), ∑ r₀ ∈ Qbox, (if J ⊆ W r₀ then 1 else 0) :=
                Finset.sum_comm
          _ ≤ ∑ J : Finset (Fin k × Fin d),
                ((minkowskiBox K (8 * X ^ 2)).filter
                  (· ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2)).card := by
                refine Finset.sum_le_sum fun J _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
                refine Finset.card_le_card fun r₀ hr₀ => ?_
                rw [Finset.mem_filter] at hr₀ ⊢
                have hr₀' := Finset.mem_filter.mp hr₀.1
                exact ⟨hr₀'.1, hmem_ideal_J r₀ hr₀'.2 J hr₀.2⟩
      exact_mod_cast hnat
    have hterm_le : ∀ J : Finset (Fin k × Fin d),
        (((minkowskiBox K (8 * X ^ 2)).filter
          (· ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2)).card : ℝ) ≤
        (17 * X ^ 2 / (Q : ℝ)) ^ d * (1 / ∏ idx ∈ J, (p idx.1 : ℝ)) := by
      intro J
      let 𝔞 : Ideal (𝓞 K) := Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2
      have hnorm_Q : Ideal.absNorm (Ideal.span {(Q : 𝓞 K)}) = Q ^ d := by
        rw [Ideal.absNorm_span_singleton]
        have hq_norm : Algebra.norm ℤ (Q : 𝓞 K) = (Q : ℤ) ^ Module.finrank ℚ K := by
          have : (Q : 𝓞 K) = algebraMap ℤ (𝓞 K) (Q : ℤ) := by simp
          rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
        rw [hq_norm, hd, Int.natAbs_pow, Int.natAbs_natCast]
      have hnorm_prod : Ideal.absNorm (∏ idx ∈ J, P idx.1 idx.2) = ∏ idx ∈ J, p idx.1 := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun idx _ => hP_norm idx.1 idx.2
      have hnorm_a : Ideal.absNorm 𝔞 = Q ^ d * ∏ idx ∈ J, p idx.1 := by
        dsimp only [𝔞]
        rw [map_mul, hnorm_Q, hnorm_prod]
      have hnorm_a_pos : 0 < Ideal.absNorm 𝔞 := by
        rw [hnorm_a]
        exact Nat.mul_pos (pow_pos hQ_pos_nat d) (Finset.prod_pos fun idx _ => (hp_prime idx.1).pos)
      have h𝔞_ne : 𝔞 ≠ ⊥ := by
        intro hbot; rw [hbot, Ideal.absNorm_bot] at hnorm_a_pos; exact lt_irrefl 0 hnorm_a_pos
      have hub := minkowski_box_ideal_upper K (by positivity : 0 ≤ 8 * X ^ 2) 𝔞 h𝔞_ne
      rw [hd] at hub
      set prodP : ℝ := ∏ idx ∈ J, (p idx.1 : ℝ) with hprodP_def
      have hprodP_pos : 0 < prodP := Finset.prod_pos fun idx _ => Nat.cast_pos.mpr (hp_prime idx.1).pos
      have hprodP_le : prodP ≤ (Q : ℝ) ^ d := by
        calc prodP
            ≤ ∏ idx : Fin k × Fin d, (p idx.1 : ℝ) := by
              rw [hprodP_def, ← Finset.prod_sdiff (Finset.subset_univ J)]
              have hge1 : 1 ≤ ∏ idx ∈ (Finset.univ : Finset (Fin k × Fin d)) \ J, (p idx.1 : ℝ) := by
                have hnat : 1 ≤ ∏ idx ∈ (Finset.univ : Finset (Fin k × Fin d)) \ J, p idx.1 :=
                  Finset.prod_pos fun (idx : Fin k × Fin d) _ => (hp_prime idx.1).pos
                exact_mod_cast hnat
              calc prodP = 1 * prodP := (one_mul _).symm
                _ ≤ (∏ idx ∈ (Finset.univ : Finset (Fin k × Fin d)) \ J, (p idx.1 : ℝ)) * prodP :=
                    mul_le_mul_of_nonneg_right hge1 hprodP_pos.le
          _ = ∏ r : Fin k, ∏ _j : Fin d, (p r : ℝ) :=
              Fintype.prod_prod_type (fun idx : Fin k × Fin d => (p idx.1 : ℝ))
          _ = (Q : ℝ) ^ d := by
              simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [hQ_def, Nat.cast_prod, Finset.prod_pow]
      have hnorm_a_cast : (Ideal.absNorm 𝔞 : ℝ) = (Q : ℝ) ^ d * prodP := by
        rw [hnorm_a]; push_cast; rfl
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hroot_eq : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / d) = (Q : ℝ) * prodP ^ ((1 : ℝ) / d) := by
        rw [hnorm_a_cast, Real.mul_rpow (by positivity) hprodP_pos.le,
          ← Real.rpow_natCast (Q : ℝ) d, ← Real.rpow_mul hQ_pos.le,
          mul_one_div_cancel hd_ne, Real.rpow_one]
      have hroot_le : (Q : ℝ) * prodP ^ ((1 : ℝ) / d) ≤ X ^ 2 := by
        have hp_rpow : prodP ^ ((1 : ℝ) / d) ≤ (Q : ℝ) := by
          calc prodP ^ ((1 : ℝ) / d)
              ≤ ((Q : ℝ) ^ d) ^ ((1 : ℝ) / d) :=
                Real.rpow_le_rpow hprodP_pos.le hprodP_le (by positivity)
            _ = (Q : ℝ) := by
                rw [← Real.rpow_natCast (Q : ℝ) d, ← Real.rpow_mul hQ_pos.le,
                  mul_one_div_cancel hd_ne, Real.rpow_one]
        calc (Q : ℝ) * prodP ^ ((1 : ℝ) / d)
            ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_left hp_rpow hQ_pos.le
          _ = (Q : ℝ) ^ 2 := (sq _).symm
          _ ≤ X ^ 2 := pow_le_pow_left₀ hQ_pos.le hX_Q 2
      have hroot_pos : 0 < (Q : ℝ) * prodP ^ ((1 : ℝ) / d) := by positivity
      have hbase_le : 1 + 2 * (8 * X ^ 2) / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d)) ≤
          17 * X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d)) := by
        have h1 : 1 ≤ X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d)) :=
          (one_le_div hroot_pos).mpr hroot_le
        linarith [show 2 * (8 * X ^ 2) / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d)) =
          16 * (X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d))) by ring,
          show 17 * X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d)) =
          17 * (X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d))) by ring]
      calc (((minkowskiBox K (8 * X ^ 2)).filter (· ∈ 𝔞)).card : ℝ)
          ≤ (1 + 2 * (8 * X ^ 2) / (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / d)) ^ d := hub
        _ = (1 + 2 * (8 * X ^ 2) / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d))) ^ d := by rw [hroot_eq]
        _ ≤ (17 * X ^ 2 / ((Q : ℝ) * prodP ^ ((1 : ℝ) / d))) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase_le d
        _ = (17 * X ^ 2 / (Q : ℝ)) ^ d * (1 / prodP) := by
            have hp_pow : (prodP ^ ((1 : ℝ) / d)) ^ d = prodP := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hprodP_pos.le,
                one_div_mul_cancel hd_ne, Real.rpow_one]
            rw [div_pow, mul_pow, div_pow, mul_pow, hp_pow]
            field_simp [hQ_pos.ne', hprodP_pos.ne']
            ring
    calc (∑ r₀ ∈ Qbox, (2 ^ (W r₀).card : ℝ))
        ≤ ∑ J : Finset (Fin k × Fin d),
            (((minkowskiBox K (8 * X ^ 2)).filter
              (· ∈ Ideal.span {(Q : 𝓞 K)} * ∏ idx ∈ J, P idx.1 idx.2)).card : ℝ) := hswap
      _ ≤ ∑ J : Finset (Fin k × Fin d),
            (17 * X ^ 2 / (Q : ℝ)) ^ d * (1 / ∏ idx ∈ J, (p idx.1 : ℝ)) :=
          Finset.sum_le_sum fun J _ => hterm_le J
      _ = (17 * X ^ 2 / (Q : ℝ)) ^ d *
            ∑ J : Finset (Fin k × Fin d), (1 / ∏ idx ∈ J, (p idx.1 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (17 * X ^ 2 / (Q : ℝ)) ^ d * ∏ idx : Fin k × Fin d, (1 + 1 / (p idx.1 : ℝ)) := by
          rw [sum_powerset_inv_prod (fun idx : Fin k × Fin d => (p idx.1 : ℝ))]
      _ = (17 * X ^ 2 / (Q : ℝ)) ^ d * (∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d := by
          congr 1
          rw [Fintype.prod_prod_type (fun idx : Fin k × Fin d => 1 + 1 / (p idx.1 : ℝ))]
          simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_pow]
      _ = (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d := (mul_pow _ _ _).symm
  -- Step 6: double-count `∑ ε, (S ε).card` and pigeonhole over `lam ∈ Qbox`
  have hS_total_ge :
      (2 : ℝ) ^ (k * d) * ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d)) ≤
      ∑ ε : Fin k × Fin d → Bool, ((S ε).card : ℝ) := by
    calc (2 : ℝ) ^ (k * d) * ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d))
        = ∑ _ε : Fin k × Fin d → Bool, ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
      _ ≤ ∑ ε : Fin k × Fin d → Bool, ((S ε).card : ℝ) :=
          Finset.sum_le_sum fun ε _ => hS_card_ge ε
  have hdouble_count :
      ∑ ε : Fin k × Fin d → Bool, ((S ε).card : ℝ) ≤
      ∑ r₀ ∈ Qbox, ((A.offDiag.filter (fun ab => qDist ab = r₀)).card : ℝ) * (2 ^ (W r₀).card : ℝ) := by
    have hnat :
        ∑ ε : Fin k × Fin d → Bool, (S ε).card ≤
        ∑ r₀ ∈ Qbox, (A.offDiag.filter (fun ab => qDist ab = r₀)).card * 2 ^ (W r₀).card := by
      have h1 : ∑ ε : Fin k × Fin d → Bool, (S ε).card =
          ∑ ab ∈ A.offDiag, (Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)).card := by
        calc ∑ ε : Fin k × Fin d → Bool, (S ε).card
            = ∑ ε : Fin k × Fin d → Bool, ∑ ab ∈ A.offDiag, (if ab ∈ S ε then 1 else 0) := by
                refine Finset.sum_congr rfl fun ε _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext ab; simp only [S, Finset.mem_filter]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
          _ = ∑ ab ∈ A.offDiag, ∑ ε : Fin k × Fin d → Bool, (if ab ∈ S ε then 1 else 0) :=
                Finset.sum_comm
          _ = ∑ ab ∈ A.offDiag,
                (Finset.univ.filter (fun ε : Fin k × Fin d → Bool => ab ∈ S ε)).card := by
                refine Finset.sum_congr rfl fun ab _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
      rw [h1]
      -- Only pairs `ab` with `qDist ab ∈ Qbox` contribute
      have h2 : ∑ ab ∈ A.offDiag, (Finset.univ.filter (fun ε => ab ∈ S ε)).card =
          ∑ r₀ ∈ Qbox, ∑ ab ∈ A.offDiag.filter (fun ab => qDist ab = r₀),
            (Finset.univ.filter (fun ε => ab ∈ S ε)).card := by
        have hsub_supp : ∀ ab ∈ A.offDiag,
            qDist ab ∉ Qbox → (Finset.univ.filter (fun ε => ab ∈ S ε)).card = 0 := by
          intro ab hab hnot
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ε _ hSε
          apply hnot
          rw [Finset.mem_filter]
          have hmem := Finset.mem_offDiag.mp hab
          exact ⟨qDist_mem_minkowskiBox hX_nonneg (hA_sub hmem.1) (hA_sub hmem.2.1),
            hS_div_Q ε ab hSε⟩
        rw [← Finset.sum_filter_of_ne (p := fun ab => qDist ab ∈ Qbox)]
        · exact (Finset.sum_fiberwise_of_maps_to
            (fun ab hab => (Finset.mem_filter.mp hab).2) _).symm.trans (by
              refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
              congr 1; ext ab; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hr₀⟩, h2⟩⟩)
        · intro ab hab hne
          by_contra hnot
          exact hne (hsub_supp ab hab hnot)
      rw [h2]
      refine Finset.sum_le_sum fun r₀ _ => ?_
      calc ∑ ab ∈ A.offDiag.filter (fun ab => qDist ab = r₀),
              (Finset.univ.filter (fun ε => ab ∈ S ε)).card
          ≤ ∑ _ab ∈ A.offDiag.filter (fun ab => qDist ab = r₀), 2 ^ (W r₀).card := by
              refine Finset.sum_le_sum fun ab hab => ?_
              have h := Finset.mem_filter.mp hab
              simpa [h.2] using hfiber_eps_le ab h.1
        _ = (A.offDiag.filter (fun ab => qDist ab = r₀)).card * 2 ^ (W r₀).card := by
              rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  -- Extract the maximum multiplicity `lam ∈ Qbox`
  have hQbox_ne : Qbox.Nonempty := by
    refine ⟨0, ?_⟩
    rw [Finset.mem_filter, mem_minkowskiBox]
    refine ⟨fun w => ?_, Ideal.zero_mem _⟩
    simp only [map_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg X)
  obtain ⟨lam, hlam_mem, hlam_max⟩ :=
    Finset.exists_max_image Qbox
      (fun r₀ => ((A.offDiag.filter (fun ab => qDist ab = r₀)).card : ℝ)) hQbox_ne
  refine ⟨lam, ?_⟩
  have hbound :
      (2 : ℝ) ^ (k * d) * ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d)) ≤
      ((A.offDiag.filter (fun ab => qDist ab = lam)).card : ℝ) *
        (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d := by
    calc (2 : ℝ) ^ (k * d) * ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d))
        ≤ ∑ ε : Fin k × Fin d → Bool, ((S ε).card : ℝ) := hS_total_ge
      _ ≤ ∑ r₀ ∈ Qbox, ((A.offDiag.filter (fun ab => qDist ab = r₀)).card : ℝ) *
            (2 ^ (W r₀).card : ℝ) := hdouble_count
      _ ≤ ∑ r₀ ∈ Qbox, ((A.offDiag.filter (fun ab => qDist ab = lam)).card : ℝ) *
            (2 ^ (W r₀).card : ℝ) :=
          Finset.sum_le_sum fun r₀ hr₀ =>
            mul_le_mul_of_nonneg_right (hlam_max r₀ hr₀) (by positivity)
      _ = ((A.offDiag.filter (fun ab => qDist ab = lam)).card : ℝ) *
            ∑ r₀ ∈ Qbox, (2 ^ (W r₀).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((A.offDiag.filter (fun ab => qDist ab = lam)).card : ℝ) *
            (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hsum_w_le (Nat.cast_nonneg _)
  have hden_pos : 0 < (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d := by
    have hX_pos : 0 < X := hQ_pos.trans_le hX_Q
    refine pow_pos (mul_pos (div_pos (by positivity) hQ_pos) ?_) d
    exact Finset.prod_pos fun r _ => by positivity
  have hfinal := (div_le_iff₀ hden_pos).mpr hbound
  refine le_trans ?_ hfinal
  -- Simplify `(2^(kd) * (A^2 / (2 * Q^d))) / ((17 X^2 / Q) * ∏ (1 + 1/p_r))^d`
  have hlhs_eq :
      (2 : ℝ) ^ (k * d) * ((A.card : ℝ) ^ 2 / (2 * (Q : ℝ) ^ d)) /
        (17 * X ^ 2 / (Q : ℝ) * ∏ r : Fin k, (1 + 1 / (p r : ℝ))) ^ d =
      ((A.card : ℝ) ^ 2 / 2) *
        ((1 / (17 * X ^ 2)) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d := by
    have hprod_eq : (∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) =
        (2 : ℝ) ^ k / ∏ r : Fin k, (1 + 1 / (p r : ℝ)) := by
      have h2k : (2 : ℝ) ^ k = ∏ _r : Fin k, (2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h2k, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hp_pos : (0 : ℝ) < (p r : ℝ) := Nat.cast_pos.mpr (hp_prime r).pos
      field_simp [hp_pos.ne']
    rw [hprod_eq, pow_mul, mul_pow, mul_pow]
    have hprod_pos : 0 < ∏ r : Fin k, (1 + 1 / (p r : ℝ)) :=
      Finset.prod_pos fun r _ => by positivity
    have hX_pos : 0 < X := hQ_pos.trans_le hX_Q
    rw [div_pow, div_pow, div_pow]
    field_simp [hQ_pos.ne', hX_pos.ne', hprod_pos.ne']
    simp [one_pow]
  rw [hlhs_eq]
  have hhalf_le : (1 / 34 : ℝ) ^ d ≤ (1 / 2 : ℝ) * (1 / 17 : ℝ) ^ d := by
    have h1 : (1 / 34 : ℝ) ^ d = (1 / 2 : ℝ) ^ d * (1 / 17 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 / 2 : ℝ) ^ d
        ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_pos
      _ = 1 / 2 := pow_one _
  calc (A.card : ℝ) ^ 2 *
          ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d
      = (A.card : ℝ) ^ 2 * ((1 / 34 : ℝ) ^ d *
          ((1 / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d)) := by
          rw [← mul_pow]; congr 2; ring
    _ ≤ (A.card : ℝ) ^ 2 * (((1 / 2 : ℝ) * (1 / 17 : ℝ) ^ d) *
          ((1 / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hhalf_le (by positivity)) (sq_nonneg _)
    _ = ((A.card : ℝ) ^ 2 / 2) *
          ((1 / (17 * X ^ 2)) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d := by
          rw [show (1 / (17 * X ^ 2)) = (1 / 17 : ℝ) * (1 / X ^ 2) by ring,
            mul_assoc (1 / 17 : ℝ), mul_pow]
          ring

end Erdos1207
