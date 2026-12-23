import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Minkowski box lattice estimates (Lemma 5 of Lee–Pohoata–Zhu, arXiv:2607.05374)

For a totally real number field `K` of degree `d = [K : ℚ]` and `X ≥ 0`, define the
symmetric Minkowski box
`B_K(X) = {α ∈ 𝓞 K : ∀ w : InfinitePlace K, w (α : K) ≤ X}`.

We prove:
1. **Lower bound** (`minkowski_box_lower`):
   `X ^ d ≤ |B_K(X)| * √|discr K|`.
2. **Ideal intersection upper bound** (`minkowski_box_ideal_upper`):
   for every nonzero ideal `𝔞 ⊆ 𝓞 K`,
   `|B_K(X) ∩ 𝔞| ≤ (1 + 2 * X / (absNorm 𝔞) ^ (1 / d)) ^ d`.
-/

open scoped NumberField ENNReal NNReal
open NumberField MeasureTheory

namespace Erdos1207

/-- Finiteness of the symmetric Minkowski box `{α ∈ 𝓞 K : ∀ w, w α ≤ X}`. -/
lemma minkowskiBox_finite (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    {a : 𝓞 K | ∀ w : InfinitePlace K, w (a : K) ≤ X}.Finite := by
  have hfin := NumberField.Embeddings.finite_of_norm_le K ℂ X
  have hsub :
      (fun a : 𝓞 K => (a : K)) '' {a : 𝓞 K | ∀ w : InfinitePlace K, w (a : K) ≤ X} ⊆
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ X} := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a.2, fun φ => ?_⟩
    have hw : (InfinitePlace.mk φ) (a : K) ≤ X := ha (InfinitePlace.mk φ)
    simpa [InfinitePlace.apply] using hw
  exact Set.Finite.of_finite_image (hfin.subset hsub)
    (fun _ _ _ _ h => NumberField.RingOfIntegers.ext h)

/-- The symmetric Minkowski box `B_K(X)` as a `Finset (𝓞 K)`. -/
noncomputable def minkowskiBox (K : Type*) [Field K] [NumberField K] (X : ℝ) : Finset (𝓞 K) :=
  (minkowskiBox_finite K X).toFinset

@[simp]
lemma mem_minkowskiBox {K : Type*} [Field K] [NumberField K] {X : ℝ} {a : 𝓞 K} :
    a ∈ minkowskiBox K X ↔ ∀ w : InfinitePlace K, w (a : K) ≤ X := by
  simp [minkowskiBox]

/-- In a totally real number field, `nrComplexPlaces K = 0` and `nrRealPlaces K = finrank ℚ K`. -/
lemma nrComplexPlaces_eq_zero_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] :
    InfinitePlace.nrComplexPlaces K = 0 := by
  classical
  rw [InfinitePlace.nrComplexPlaces, Fintype.card_eq_zero_iff]
  exact ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)⟩

lemma nrRealPlaces_eq_finrank_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] :
    InfinitePlace.nrRealPlaces K = Module.finrank ℚ K := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [nrComplexPlaces_eq_zero_of_isTotallyReal K, mul_zero, add_zero] at h
  exact h

lemma card_infinitePlace_eq_finrank_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  classical
  have hsum := InfinitePlace.sum_mult_eq (K := K)
  have hmult : ∀ w : InfinitePlace K, InfinitePlace.mult w = 1 := fun w => by
    simp [InfinitePlace.mult, IsTotallyReal.isReal w]
  simp_rw [hmult, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- Lower bound of Lemma 5 (arXiv:2607.05374):
for a totally real number field `K` of degree `d` and any `X ≥ 0`,
`X ^ d ≤ |B_K(X)| * √|discr K|`. -/
theorem minkowski_box_lower (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    {X : ℝ} (hX : 0 ≤ X) :
    X ^ Module.finrank ℚ K ≤
      ((minkowskiBox K X).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  classical
  set d := Module.finrank ℚ K with hd_def
  rcases hX.eq_or_lt with rfl | hXpos
  · rw [zero_pow (Module.finrank_pos.ne')]
    positivity
  let f : InfinitePlace K → ℝ≥0 := fun _ => Real.toNNReal (X / 2)
  let t : Set (mixedEmbedding.mixedSpace K) := mixedEmbedding.convexBodyLT K f
  let F : Set (mixedEmbedding.mixedSpace K) := ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)
  let L : AddSubgroup (mixedEmbedding.mixedSpace K) :=
    (Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K))).toAddSubgroup
  have hfund : IsAddFundamentalDomain L F volume :=
    ZSpan.isAddFundamentalDomain' (mixedEmbedding.latticeBasis K) volume
  have : Countable L := by
    change Countable (Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K)))
    infer_instance
  have hnrC : InfinitePlace.nrComplexPlaces K = 0 := nrComplexPlaces_eq_zero_of_isTotallyReal K
  have hnrR : InfinitePlace.nrRealPlaces K = d := nrRealPlaces_eq_finrank_of_isTotallyReal K
  have hcardW : Fintype.card (InfinitePlace K) = d := card_infinitePlace_eq_finrank_of_isTotallyReal K
  have hvol_t : volume t = ENNReal.ofReal (X ^ d) := by
    rw [mixedEmbedding.convexBodyLT_volume]
    have hfac : (mixedEmbedding.convexBodyLTFactor K : ℝ≥0∞) = (2 : ℝ≥0∞) ^ d := by
      simp [mixedEmbedding.convexBodyLTFactor, hnrC, hnrR]
    have hprod : ((∏ w : InfinitePlace K, (f w) ^ InfinitePlace.mult w : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal ((X / 2) ^ d) := by
      have hm : ∀ w : InfinitePlace K, InfinitePlace.mult w = 1 := fun w => by
        unfold InfinitePlace.mult
        exact if_pos (IsTotallyReal.isReal w)
      have hpr : (∏ w : InfinitePlace K, f w ^ InfinitePlace.mult w) =
          (Real.toNNReal (X / 2)) ^ d := by
        simp_rw [hm, pow_one, f]
        rw [Finset.prod_const, Finset.card_univ, hcardW]
      rw [hpr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
        Real.coe_toNNReal _ (by positivity)]
    rw [hfac, hprod, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), ← mul_pow]
    congr 1; ring
  have hvol_F : volume F = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
    rw [mixedEmbedding.volume_fundamentalDomain_latticeBasis, hnrC, pow_zero, one_mul]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp [Int.norm_eq_abs]
  have ht_meas : MeasurableSet t := by
    refine (MeasurableSet.pi Set.countable_univ fun _ _ => Metric.isOpen_ball.measurableSet).prod
      (MeasurableSet.pi Set.countable_univ fun _ _ => Metric.isOpen_ball.measurableSet)
  -- Express `volume t` as `∫⁻ x in F, ∑' g : L, indicator t 1 (g + x)`
  have hsum_eq : volume t = ∫⁻ x in F, ∑' g : L,
      t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x) := by
    calc volume t
        = ∫⁻ x, t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) x := by
            rw [lintegral_indicator_one ht_meas]
      _ = ∑' g : L,
            ∫⁻ x in F, t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x) := by
            simpa [AddSubgroup.vadd_def, vadd_eq_add] using
              hfund.lintegral_eq_tsum'' (t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞))
      _ = ∫⁻ x in F, ∑' g : L,
            t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x) := by
            symm
            refine lintegral_tsum fun g => ?_
            exact (((measurable_const.indicator ht_meas).comp
              (measurable_const_add (g : mixedEmbedding.mixedSpace K))).aemeasurable)
  -- Bound the pointwise fiber sum by `(minkowskiBox K X).card`
  have hfiber_le : ∀ x : mixedEmbedding.mixedSpace K,
      (∑' g : L,
        t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x)) ≤
      ((minkowskiBox K X).card : ℝ≥0∞) := by
    intro x
    by_cases hne : ∃ g₀ : L, (g₀ : mixedEmbedding.mixedSpace K) + x ∈ t
    · obtain ⟨g₀, hg₀⟩ := hne
      let S : Set L := {g : L | (g : mixedEmbedding.mixedSpace K) + x ∈ t}
      have htsum_eq :
          (∑' g : L,
            t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x)) =
          ∑' _ : S, (1 : ℝ≥0∞) := by
        rw [← tsum_subtype_eq_of_support_subset (s := S)]
        · refine tsum_congr fun g => ?_
          have hg : (g.1 : mixedEmbedding.mixedSpace K) + x ∈ t := g.2
          simp [Set.indicator_of_mem hg]
        · intro g hg
          simp only [Function.mem_support, ne_eq, Set.indicator_apply_eq_zero,
            Pi.one_apply, one_ne_zero, imp_false, not_not] at hg
          exact hg
      rw [htsum_eq]
      -- Construct injection `S → minkowskiBox K X` via `g ↦ α(g - g₀)`
      have hmap : ∀ g : S, ∃ a : 𝓞 K,
          mixedEmbedding K (a : K) = (g.1 : mixedEmbedding.mixedSpace K) -
            (g₀ : mixedEmbedding.mixedSpace K) ∧ a ∈ minkowskiBox K X := by
        intro g
        have hdiff_mem : (g.1 : mixedEmbedding.mixedSpace K) -
            (g₀ : mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.integerLattice K :=
          (mixedEmbedding.mem_span_latticeBasis K).mp (L.sub_mem g.1.2 g₀.2)
        obtain ⟨a, ha⟩ := hdiff_mem
        refine ⟨a, ?_, ?_⟩
        · exact ha
        · rw [mem_minkowskiBox]
          intro w
          have h1 := g.2
          have h2 := hg₀
          have hna : mixedEmbedding.normAtPlace w (mixedEmbedding K (a : K)) = w (a : K) :=
            mixedEmbedding.normAtPlace_apply w (a : K)
          have heq : mixedEmbedding K (a : K) =
              ((g.1 : mixedEmbedding.mixedSpace K) + x) -
              ((g₀ : mixedEmbedding.mixedSpace K) + x) := by
            rw [show (a : K) = algebraMap (𝓞 K) K a from rfl]
            calc mixedEmbedding K (algebraMap (𝓞 K) K a)
                = (g.1 : mixedEmbedding.mixedSpace K) - (g₀ : mixedEmbedding.mixedSpace K) := ha
              _ = ((g.1 : mixedEmbedding.mixedSpace K) + x) -
                    ((g₀ : mixedEmbedding.mixedSpace K) + x) := by abel
          have hw_real : InfinitePlace.IsReal w := IsTotallyReal.isReal w
          have h1w : mixedEmbedding.normAtPlace w ((g.1 : mixedEmbedding.mixedSpace K) + x) < X / 2 := by
            rw [mixedEmbedding.normAtPlace_apply_of_isReal hw_real]
            have hw1 := h1.1 ⟨w, hw_real⟩
            simp only [Metric.mem_ball, dist_zero_right] at hw1
            simpa [f, Real.coe_toNNReal _ (by positivity : 0 ≤ X / 2)] using hw1 (Set.mem_univ _)
          have h2w : mixedEmbedding.normAtPlace w ((g₀ : mixedEmbedding.mixedSpace K) + x) < X / 2 := by
            rw [mixedEmbedding.normAtPlace_apply_of_isReal hw_real]
            have hw2 := h2.1 ⟨w, hw_real⟩
            simp only [Metric.mem_ball, dist_zero_right] at hw2
            simpa [f, Real.coe_toNNReal _ (by positivity : 0 ≤ X / 2)] using hw2 (Set.mem_univ _)
          calc w (a : K)
              = mixedEmbedding.normAtPlace w (mixedEmbedding K (a : K)) := hna.symm
            _ = mixedEmbedding.normAtPlace w (((g.1 : mixedEmbedding.mixedSpace K) + x) +
                  (-((g₀ : mixedEmbedding.mixedSpace K) + x))) := by
                  rw [heq, sub_eq_add_neg]
            _ ≤ mixedEmbedding.normAtPlace w ((g.1 : mixedEmbedding.mixedSpace K) + x) +
                  mixedEmbedding.normAtPlace w (-((g₀ : mixedEmbedding.mixedSpace K) + x)) :=
                  mixedEmbedding.normAtPlace_add_le w _ _
            _ = mixedEmbedding.normAtPlace w ((g.1 : mixedEmbedding.mixedSpace K) + x) +
                  mixedEmbedding.normAtPlace w ((g₀ : mixedEmbedding.mixedSpace K) + x) := by
                  rw [mixedEmbedding.normAtPlace_neg]
            _ ≤ X / 2 + X / 2 := add_le_add h1w.le h2w.le
            _ = X := by ring
      choose φ hφ_eq hφ_mem using hmap
      have hφ_inj : Function.Injective φ := by
        intro g₁ g₂ h
        apply Subtype.ext
        apply Subtype.ext
        have h1 := hφ_eq g₁
        have h2 := hφ_eq g₂
        rw [h] at h1
        exact sub_left_inj.mp (h1.symm.trans h2)
      let ψ : S → minkowskiBox K X := fun g => ⟨φ g, hφ_mem g⟩
      have hψ_inj : Function.Injective ψ := fun g₁ g₂ h => hφ_inj (congrArg Subtype.val h)
      have : Finite S := Finite.of_injective ψ hψ_inj
      let : Fintype S := Fintype.ofFinite S
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hle : Fintype.card S ≤ (minkowskiBox K X).card := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ_inj
      exact_mod_cast hle
    · push Not at hne
      have hzero : ∀ g : L,
          t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x) = 0 :=
        fun g => Set.indicator_of_notMem (hne g) _
      simp [hzero]
  have hineq : ENNReal.ofReal (X ^ d) ≤
      ((minkowskiBox K X).card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
    rw [← hvol_t, ← hvol_F, hsum_eq]
    calc ∫⁻ x in F, ∑' g : L,
            t.indicator (1 : mixedEmbedding.mixedSpace K → ℝ≥0∞) ((g : mixedEmbedding.mixedSpace K) + x)
        ≤ ∫⁻ _x in F, ((minkowskiBox K X).card : ℝ≥0∞) :=
            lintegral_mono hfiber_le
      _ = ((minkowskiBox K X).card : ℝ≥0∞) * volume F := by
            rw [setLIntegral_const]
  rw [← ENNReal.ofReal_natCast (minkowskiBox K X).card,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hineq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq

open scoped Classical in
/-- Upper bound of Lemma 5 (arXiv:2607.05374):
for a totally real number field `K` of degree `d`, `X ≥ 0`, and any nonzero ideal `𝔞 ⊆ 𝓞 K`,
`|B_K(X) ∩ 𝔞| ≤ (1 + 2 * X / (absNorm 𝔞)^(1/d))^d`. -/
theorem minkowski_box_ideal_upper (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    {X : ℝ} (hX : 0 ≤ X) (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    (((minkowskiBox K X).filter (· ∈ 𝔞)).card : ℝ) ≤
      (1 + 2 * X / (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ Module.finrank ℚ K := by
  classical
  set d := Module.finrank ℚ K with hd_def
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hnorm_pos_nat : 0 < Ideal.absNorm 𝔞 :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero h𝔞)
  have hnorm_pos : (0 : ℝ) < (Ideal.absNorm 𝔞 : ℝ) := Nat.cast_pos.mpr hnorm_pos_nat
  set s : ℝ := (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / d) with hs_def
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hnorm_pos _
  have hs_pow : s ^ d = (Ideal.absNorm 𝔞 : ℝ) := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le,
      one_div_mul_cancel hd_ne, Real.rpow_one]
  set S : Finset (𝓞 K) := (minkowskiBox K X).filter (· ∈ 𝔞)
  -- Real embedding at each infinite place of a totally real field
  let σ : InfinitePlace K → (K →+* ℝ) := fun w =>
    InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hσ_abs : ∀ (w : InfinitePlace K) (x : K), |σ w x| = w x := fun w x => by
    have := InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) x
    simpa [σ, Real.norm_eq_abs] using this
  -- Every pair of distinct elements of `S` is separated by at least `s` at some real place
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ w : InfinitePlace K, s ≤ |σ w (a : K) - σ w (b : K)| := by
    intro a ha b hb hne
    have hmem : a - b ∈ 𝔞 := 𝔞.sub_mem (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hle_span : Ideal.span {a - b} ≤ 𝔞 :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hdvd : Ideal.absNorm 𝔞 ∣ Ideal.absNorm (Ideal.span {a - b}) :=
      Ideal.absNorm_dvd_absNorm_of_le hle_span
    have hspan_pos : 0 < Ideal.absNorm (Ideal.span {a - b}) := by
      rw [Ideal.absNorm_span_singleton]
      exact Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hsub_ne)
    have hnorm_le : (Ideal.absNorm 𝔞 : ℝ) ≤ |(Algebra.norm ℚ ((a - b : 𝓞 K) : K) : ℝ)| := by
      have hnat : Ideal.absNorm 𝔞 ≤ Ideal.absNorm (Ideal.span {a - b}) :=
        Nat.le_of_dvd hspan_pos hdvd
      rw [Ideal.absNorm_span_singleton] at hnat
      have hcast : (Ideal.absNorm 𝔞 : ℝ) ≤ ((Algebra.norm ℤ (a - b)).natAbs : ℝ) :=
        by exact_mod_cast hnat
      have hrat : (Algebra.norm ℚ ((a - b : 𝓞 K) : K) : ℝ) = ((Algebra.norm ℤ (a - b) : ℤ) : ℝ) := by
        rw [← Algebra.coe_norm_int]
        simp
      rw [hrat, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact hcast
    have hprod_eq : |(Algebra.norm ℚ ((a - b : 𝓞 K) : K) : ℝ)| =
        ∏ w : InfinitePlace K, w ((a - b : 𝓞 K) : K) := by
      have h := InfinitePlace.prod_eq_abs_norm ((a - b : 𝓞 K) : K)
      have hmult : ∀ w : InfinitePlace K, InfinitePlace.mult w = 1 := fun w => by
        simp [InfinitePlace.mult, IsTotallyReal.isReal w]
      simpa [hmult] using h.symm
    have hcardW : Fintype.card (InfinitePlace K) = d := card_infinitePlace_eq_finrank_of_isTotallyReal K
    by_contra hall
    push Not at hall
    have hprod_lt : ∏ w : InfinitePlace K, w ((a - b : 𝓞 K) : K) < s ^ d := by
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have hw0_lt : w₀ ((a - b : 𝓞 K) : K) < s := by
        rw [← hσ_abs w₀ ((a - b : 𝓞 K) : K)]
        simpa [map_sub] using hall w₀
      have herase_le : ∏ w ∈ Finset.univ.erase w₀, w ((a - b : 𝓞 K) : K) ≤
          ∏ _w ∈ Finset.univ.erase w₀, s := by
        gcongr with w _
        rw [← hσ_abs w ((a - b : 𝓞 K) : K)]
        exact (by simpa [map_sub] using hall w : |σ w ((a - b : 𝓞 K) : K)| < s).le
      have h1 : w₀ ((a - b : 𝓞 K) : K) * ∏ w ∈ Finset.univ.erase w₀, w ((a - b : 𝓞 K) : K) <
          s * ∏ _w ∈ Finset.univ.erase w₀, s :=
        calc w₀ ((a - b : 𝓞 K) : K) * ∏ w ∈ Finset.univ.erase w₀, w ((a - b : 𝓞 K) : K)
            ≤ w₀ ((a - b : 𝓞 K) : K) * ∏ _w ∈ Finset.univ.erase w₀, s :=
                mul_le_mul_of_nonneg_left herase_le (AbsoluteValue.nonneg w₀.1 _)
          _ < s * ∏ _w ∈ Finset.univ.erase w₀, s :=
                mul_lt_mul_of_pos_right hw0_lt (Finset.prod_pos fun _ _ => hs_pos)
      rw [Finset.mul_prod_erase Finset.univ (fun w => w ((a - b : 𝓞 K) : K)) (Finset.mem_univ w₀),
        Finset.mul_prod_erase Finset.univ (fun _ => s) (Finset.mem_univ w₀),
        Finset.prod_const, Finset.card_univ, hcardW] at h1
      exact h1
    rw [hs_pow] at hprod_lt
    linarith [hnorm_le, hprod_eq]
  -- Disjoint open cubes in `InfinitePlace K → ℝ`
  let cube : 𝓞 K → Set (InfinitePlace K → ℝ) := fun a =>
    Set.univ.pi fun w => Set.Ioo (σ w (a : K) - s / 2) (σ w (a : K) + s / 2)
  let big : Set (InfinitePlace K → ℝ) :=
    Set.univ.pi fun _ => Set.Ioo (-X - s / 2) (X + s / 2)
  have hdisj : (S : Set (𝓞 K)).PairwiseDisjoint cube := by
    intro a ha b hb hne
    change Disjoint (cube a) (cube b)
    rw [Set.disjoint_left]
    intro x hxa hxb
    obtain ⟨w, hw⟩ := hsep a ha b hb hne
    have h1 := hxa w (Set.mem_univ w)
    have h2 := hxb w (Set.mem_univ w)
    have : |σ w (a : K) - σ w (b : K)| < s := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  have hsub : (⋃ a ∈ S, cube a) ⊆ big := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    intro w _
    have hbw : |σ w (a : K)| ≤ X := by
      rw [hσ_abs]
      exact mem_minkowskiBox.mp (Finset.mem_filter.mp ha).1 w
    have h1 := hxa w (Set.mem_univ w)
    rw [abs_le] at hbw
    exact ⟨by linarith [h1.1, hbw.1], by linarith [h1.2, hbw.2]⟩
  have hmeas : ∀ a : 𝓞 K, MeasurableSet (cube a) := fun a =>
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  have hcardW : Fintype.card (InfinitePlace K) = d := card_infinitePlace_eq_finrank_of_isTotallyReal K
  have hvol_cube : ∀ a : 𝓞 K, volume (cube a) = ENNReal.ofReal (s ^ d) := fun a => by
    rw [volume_pi_pi]
    simp_rw [Real.volume_Ioo]
    have hlen : ∀ w : InfinitePlace K, (σ w (a : K) + s / 2) - (σ w (a : K) - s / 2) = s := by
      intro w; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, hcardW, ENNReal.ofReal_pow hs_pos.le]
  have hvol_big : volume big = ENNReal.ofReal ((2 * X + s) ^ d) := by
    rw [volume_pi_pi]
    simp_rw [Real.volume_Ioo]
    have hlen : (X + s / 2) - (-X - s / 2) = 2 * X + s := by ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, hcardW,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * X + s)]
  have hvol_le : volume (⋃ a ∈ S, cube a) ≤ volume big := measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun a _ => hmeas a)] at hvol_le
  simp_rw [hvol_cube, Finset.sum_const, nsmul_eq_mul, hvol_big] at hvol_le
  rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal : (S.card : ℝ) * s ^ d ≤ (2 * X + s) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hdiv : (S.card : ℝ) ≤ ((2 * X + s) / s) ^ d := by
    rw [div_pow, le_div_iff₀ (pow_pos hs_pos d)]
    exact hreal
  have hsimp : (2 * X + s) / s = 1 + 2 * X / s := by
    field_simp [hs_pos.ne']
    ring
  rw [hsimp] at hdiv
  exact hdiv

end Erdos1207
