import SawinTotallyRealTowers.SawinTotallyRealTower
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Exact degree-`2^i` totally real tower (Proposition 4 of Lee–Pohoata–Zhu, arXiv:2607.05374)

We extract from `ClassFieldTower.Sawin.exists_sawinInfinite_totallyReal_split_field`
(from `n-yamaguchi-0729/SawinTotallyRealTowers`, pinned at `0301b51ee19870f9d9483bae163d847049eda631`)
an infinite set `Q` of rational primes `q ≡ 1 (mod 4)` and, for every `i : ℕ`,
a totally real Galois number field `K` of **exact** degree `[K : ℚ] = 2^i`,
discriminant `|discr K| ≤ 255255^(2^i)`, in which every `q ∈ Q` splits completely into
`2^i` distinct maximal ideals of norm `q` with residue field `ZMod q`.
-/

set_option linter.style.haveILetI false

open scoped NumberField
open NumberField IsDedekindDomain

namespace Erdos1207

/-- Every finite `p`-group of order `p^m` has a normal subgroup of order `p^k`
for every `k ≤ m`. -/
theorem exists_normal_subgroup_card_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {m : ℕ} (hm : Nat.card G = p ^ m) :
    ∀ k ≤ m, ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k := by
  induction m generalizing G with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨⊥, inferInstance, by simp⟩
  | succ m ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨⊥, inferInstance, by simp⟩
    · have hp : p.Prime := Fact.out
      have hcard_gt : 1 < Nat.card G := by
        rw [hm]
        exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
      haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
      have hZ_nt : Nontrivial (Subgroup.center G) := hG.center_nontrivial
      have hZ_pg : IsPGroup p (Subgroup.center G) := hG.to_subgroup (Subgroup.center G)
      have hZ_dvd : p ∣ Nat.card (Subgroup.center G) := by
        obtain ⟨n, hn⟩ := hZ_pg.exists_card_eq
        have hn_ne : n ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hn
          have := Finite.one_lt_card_iff_nontrivial.mpr hZ_nt
          omega
        rw [hn]
        exact dvd_pow_self p hn_ne
      haveI : Fintype (Subgroup.center G) := Fintype.ofFinite _
      have hZ_dvd' : p ∣ Fintype.card (Subgroup.center G) := by
        rwa [← Nat.card_eq_fintype_card]
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hZ_dvd'
      let Z : Subgroup G := Subgroup.zpowers z.1
      have hZ_le_center : Z ≤ Subgroup.center G :=
        Subgroup.zpowers_le.mpr z.2
      haveI hZ_norm : Z.Normal :=
        ⟨fun n hn g => by have hc := Subgroup.mem_center_iff.mp (hZ_le_center hn) g; rwa [hc, mul_assoc, mul_inv_cancel, mul_one]⟩
      have hZ_ord : orderOf z.1 = p := by
        rw [Subgroup.orderOf_coe]
        exact hz
      have hZ_card : Nat.card Z = p := by
        rw [Nat.card_zpowers, hZ_ord]
      have hQ_card : Nat.card (G ⧸ Z) = p ^ m := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [hm, hZ_card, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
      have hQ_pg : IsPGroup p (G ⧸ Z) :=
        hG.of_surjective (QuotientGroup.mk' Z) QuotientGroup.mk_surjective
      obtain ⟨K, hK_norm, hK_card⟩ := ih hQ_pg hQ_card (k - 1) (by omega)
      let H : Subgroup G := K.comap (QuotientGroup.mk' Z)
      haveI : H.Normal := Subgroup.Normal.comap hK_norm (QuotientGroup.mk' Z)
      refine ⟨H, inferInstance, ?_⟩
      have hmap : H.map (QuotientGroup.mk' Z) = K :=
        Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K
      have hindex : H.index = K.index := by
        dsimp only [H]
        exact Subgroup.index_comap_of_surjective K QuotientGroup.mk_surjective
      have hH_mul : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
      have hK_mul : K.index * Nat.card K = Nat.card (G ⧸ Z) := Subgroup.index_mul_card K
      have hK_idx_pos : 0 < K.index := Nat.pos_of_mul_pos_right (by rw [hK_mul, hQ_card]; exact pow_pos hp.pos m)
      have hk_eq : k = (k - 1) + 1 := by omega
      have : K.index * Nat.card H = K.index * (p ^ k) := by
        calc K.index * Nat.card H
            = H.index * Nat.card H := by rw [hindex]
          _ = p ^ (m + 1) := by rw [hH_mul, hm]
          _ = (K.index * Nat.card K) * p := by rw [pow_succ, ← hQ_card, ← hK_mul]
          _ = K.index * (p ^ (k - 1) * p) := by rw [hK_card, mul_assoc]
          _ = K.index * (p ^ k) := by rw [← pow_succ, ← hk_eq]
      exact Nat.eq_of_mul_eq_mul_left hK_idx_pos this

/-- A totally real number field of exact degree `2^i` with bounded discriminant
in which every prime in `Q` splits completely. -/
structure TowerField (Q : Set ℕ) (i : ℕ) where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [numberField : NumberField K]
  [isTotallyReal : IsTotallyReal K]
  finrank_eq : Module.finrank ℚ K = 2 ^ i
  discr_le : |(NumberField.discr K : ℝ)| ≤ (255255 : ℝ) ^ (2 ^ i)
  split : ∀ q ∈ Q, ∃ factors : Finset (Ideal (𝓞 K)),
    factors.card = 2 ^ i ∧ ∀ P ∈ factors, P.IsMaximal ∧ (q : 𝓞 K) ∈ P

attribute [instance] TowerField.field TowerField.charZero TowerField.numberField
  TowerField.isTotallyReal

/-- Proposition 4 of Lee–Pohoata–Zhu (arXiv:2607.05374), extracted from
`SawinTotallyRealTowers`: an infinite set `Q` of primes `q ≡ 1 (mod 4)` and, for every
`i : ℕ`, a totally real number field of exact degree `2^i` and root discriminant
at most `255255` in which every `q ∈ Q` splits completely. -/
theorem prop_tower_pow_two :
    ∃ Q : Set ℕ, Q.Infinite ∧ (∀ q ∈ Q, q.Prime ∧ q % 4 = 1) ∧
      ∀ i : ℕ, Nonempty (TowerField Q i) := by
  classical
  open ClassFieldTower.Sawin AlgebraicNumberTheory.PrimeSelection
    AlgebraicNumberTheory.DiscriminantBounds in
  obtain ⟨primes, L, hGal, _, hInfinite, hL, hprimes, _, hsplit⟩ :=
    ClassFieldTower.Sawin.exists_sawinInfinite_totallyReal_split_field
  let Q : Set ℕ := Set.range (fun n : ℕ ↦ (primes n).val)
  have hQ : Q.Infinite :=
    Set.infinite_of_forall_exists_gt
      (fun a ↦ ⟨(primes a).val, ⟨a, rfl⟩, (hprimes a).1⟩)
  refine ⟨Q, hQ, ?_, ?_⟩
  · rintro q ⟨n, rfl⟩
    exact ⟨(primes n).property, (hprimes n).2.2⟩
  · intro i
    obtain ⟨E, hE, hN⟩ :=
      @AlgebraicNumberTheory.exists_finiteGaloisIntermediateField_le_finrank_ge_of_infinite_aut
        ℚ (AlgebraicClosure ℚ) _ _ _ L hGal hInfinite (2 ^ i)
    letI instNF_E : NumberField E := NumberField.of_module_finite ℚ E
    letI instGal_E : IsGalois ℚ E := E.isGalois
    have hAdm :=
      (ClassFieldTower.Sawin.isAdmissibleFiniteLayer_iff_le_maximalRealProPOutside
        2 ClassFieldTower.Sawin.sawinRationalPrimeSupport E).mpr (hE.trans hL)
    have hP2 : IsPGroup 2 (E ≃ₐ[ℚ] E) := hAdm.1
    obtain ⟨m, hm⟩ := hP2.exists_card_eq
    have hdeg_E : Module.finrank ℚ E = 2 ^ m := by
      rw [← IsGalois.card_aut_eq_finrank ℚ E, hm]
    have him : i ≤ m := by
      by_contra hlt
      push Not at hlt
      have : 2 ^ m < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨H, hH_norm, hH_card⟩ :=
      exists_normal_subgroup_card_pow hP2 hm (m - i) (Nat.sub_le m i)
    let K₀ : IntermediateField ℚ E := IntermediateField.fixedField H
    haveI : IsGalois ℚ K₀ := by
      haveI := hH_norm
      exact IsGalois.of_fixedField_normal_subgroup H
    have hdeg_K₀ : Module.finrank ℚ K₀ = 2 ^ i := by
      have hmul := Module.finrank_mul_finrank ℚ K₀ E
      have htop : Module.finrank K₀ E = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      rw [htop, hH_card, hdeg_E] at hmul
      have hpow : 2 ^ i * 2 ^ (m - i) = 2 ^ m := by
        rw [← pow_add, Nat.add_sub_of_le him]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) (m - i)) (hmul.trans hpow.symm)
    let K₁ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.lift K₀
    let eK : K₀ ≃ₐ[ℚ] K₁ := IntermediateField.liftAlgEquiv K₀
    have : FiniteDimensional ℚ K₁ := eK.toLinearEquiv.finiteDimensional
    have : IsGalois ℚ K₁ := IsGalois.of_algEquiv eK
    have hdeg_K₁ : Module.finrank ℚ K₁ = 2 ^ i := by
      rw [← eK.toLinearEquiv.finrank_eq, hdeg_K₀]
    let F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) :=
      { toIntermediateField := K₁, finiteDimensional := eK.toLinearEquiv.finiteDimensional, isGalois := IsGalois.of_algEquiv eK }
    have hFE : F.toIntermediateField ≤ E.toIntermediateField := IntermediateField.lift_le K₀
    have hFL : F.toIntermediateField ≤ L := hFE.trans hE
    letI instNF_F : NumberField F := NumberField.of_module_finite ℚ F
    letI instGal_F : IsGalois ℚ F := F.isGalois
    have hAdm_F :=
      (ClassFieldTower.Sawin.isAdmissibleFiniteLayer_iff_le_maximalRealProPOutside
        2 ClassFieldTower.Sawin.sawinRationalPrimeSupport F).mpr (hFL.trans hL)
    letI instTR_F : IsTotallyReal F :=
      (ClassFieldTower.Sawin.isUnramifiedAtInfinitePlaces_rat_iff_isTotallyReal F).mp hAdm_F.2.2
    have hdiscr_nat :=
      ClassFieldTower.Sawin.discr_natAbs_le_of_sawin_ramification F hAdm_F.1 hAdm_F.2.1
    have hdeg_F : Module.finrank ℚ F = 2 ^ i := hdeg_K₁
    have hdiscr_real : |(NumberField.discr F : ℝ)| ≤ (255255 : ℝ) ^ (2 ^ i) := by
      have hcast : ((NumberField.discr F).natAbs : ℝ) ≤ ((255255 ^ Module.finrank ℚ F : ℕ) : ℝ) :=
        by exact_mod_cast hdiscr_nat
      rw [Nat.cast_pow, Nat.cast_ofNat, hdeg_F] at hcast
      simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using hcast
    refine ⟨⟨F, hdeg_F, hdiscr_real, ?_⟩⟩
    rintro q ⟨n, rfl⟩
    have := AlgebraicNumberTheory.PrimeSelection.exists_finset_maximalIdeals_of_finitePlaceSplitsCompletely
      F (primes n) (hsplit F hFL n)
    simpa only [hdeg_F] using this

/-- Given a completely split prime `q` in a number field `K` of degree `d`,
the `d` distinct maximal ideals containing `q` multiply to `(q)`, each has
norm `q`, and each residue field is isomorphic to `ZMod q`. -/
lemma split_prime_ideals_props {K : Type*} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) (factors : Finset (Ideal (𝓞 K)))
    (hcard : factors.card = Module.finrank ℚ K)
    (hmem : ∀ P ∈ factors, P.IsMaximal ∧ (q : 𝓞 K) ∈ P) :
    (Ideal.span {(q : 𝓞 K)} = ∏ P ∈ factors, P) ∧
    (∀ P ∈ factors, Ideal.absNorm P = q) ∧
    (∀ P ∈ factors, Nonempty (ZMod q ≃+* (𝓞 K ⧸ P))) ∧
    ((factors : Set (Ideal (𝓞 K))).Pairwise IsCoprime) := by
  classical
  have hpair : (factors : Set (Ideal (𝓞 K))).Pairwise IsCoprime := by
    intro P₁ hP₁ P₂ hP₂ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((hmem P₁ hP₁).1.coprime_of_ne (hmem P₂ hP₂).1 hne)
  have hle_each : ∀ P ∈ factors, Ideal.span {(q : 𝓞 K)} ≤ P := fun P hP =>
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmem P hP).2)
  have hprod_eq_inf : ∀ s : Finset (Ideal (𝓞 K)),
      (s : Set (Ideal (𝓞 K))).Pairwise IsCoprime →
      (∏ P ∈ s, P) = ⨅ P ∈ s, P := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.iInf_insert]
      have ht : (t : Set (Ideal (𝓞 K))).Pairwise IsCoprime := hs.mono (by simp)
      have hcop : IsCoprime a (∏ P ∈ t, P) :=
        IsCoprime.prod_right fun P hP =>
          hs (by simp) (by simp [hP]) (fun h => ha (h ▸ hP))
      rw [← ih ht, Ideal.mul_eq_inf_of_isCoprime hcop]
  have hle_prod : Ideal.span {(q : 𝓞 K)} ≤ ∏ P ∈ factors, P := by
    rw [hprod_eq_inf factors hpair]
    exact le_iInf fun P => le_iInf fun hP => hle_each P hP
  have hnorm_span : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have hq_norm : Algebra.norm ℤ (q : 𝓞 K) = (q : ℤ) ^ Module.finrank ℚ K := by
      have : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    rw [hq_norm, Int.natAbs_pow, Int.natAbs_natCast]
  have hdvd_norm : (∏ P ∈ factors, Ideal.absNorm P) ∣ q ^ Module.finrank ℚ K := by
    rw [← map_prod Ideal.absNorm, ← hnorm_span]
    exact Ideal.absNorm_dvd_absNorm_of_le hle_prod
  have hprod_ne : (∏ P ∈ factors, Ideal.absNorm P) ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd_norm (pow_pos hq.pos _))
  have hchar_ge : ∀ P ∈ factors, q ≤ Ideal.absNorm P := by
    intro P hP
    haveI : P.IsMaximal := (hmem P hP).1
    haveI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hq0 : (q : 𝓞 K) = 0 := by
        simpa [hbot] using (hmem P hP).2
      exact hq.ne_zero (by exact_mod_cast hq0)
    have hq_zero : ((q : ℕ) : 𝓞 K ⧸ P) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem P hP).2
    have hchar : CharP (𝓞 K ⧸ P) q := by
      refine (CharP.charP_iff_prime_eq_zero hq).mpr hq_zero
    haveI : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp ((Finset.prod_ne_zero_iff.mp hprod_ne) P hP)
    let f : ZMod q →+* (𝓞 K ⧸ P) := ZMod.castHom (dvd_refl q) (𝓞 K ⧸ P)
    haveI : Fact q.Prime := ⟨hq⟩
    have hfinj : Function.Injective f := f.injective
    have hcard_le : Fintype.card (ZMod q) ≤ Nat.card (𝓞 K ⧸ P) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective f hfinj
    have hnc : Ideal.absNorm P = Nat.card (𝓞 K ⧸ P) := rfl; rw [hnc]
    simpa [ZMod.card] using hcard_le
  have hprod_ge : q ^ Module.finrank ℚ K ≤ ∏ P ∈ factors, Ideal.absNorm P := by
    calc q ^ Module.finrank ℚ K
        = ∏ _P ∈ factors, q := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ P ∈ factors, Ideal.absNorm P := by
          gcongr with P hP
          exact hchar_ge P hP
  have hprod_eq : ∏ P ∈ factors, Ideal.absNorm P = q ^ Module.finrank ℚ K :=
    Nat.le_antisymm (Nat.le_of_dvd (pow_pos hq.pos _) hdvd_norm) hprod_ge
  have hnorm_each : ∀ P ∈ factors, Ideal.absNorm P = q := by
    intro P hP
    by_contra hne
    have hgt : q < Ideal.absNorm P := lt_of_le_of_ne (hchar_ge P hP) (Ne.symm hne)
    have hrest : ∏ _P' ∈ factors.erase P, q ≤
        ∏ P' ∈ factors.erase P, Ideal.absNorm P' := by
      gcongr with P' hP'
      exact hchar_ge P' (Finset.mem_of_mem_erase hP')
    have h1 : q * ∏ _P' ∈ factors.erase P, q <
        Ideal.absNorm P * ∏ P' ∈ factors.erase P, Ideal.absNorm P' :=
      Nat.mul_lt_mul_of_lt_of_le' hgt hrest (Finset.prod_pos fun _ _ => hq.pos)
    rw [Finset.mul_prod_erase factors (fun _ => q) hP,
      Finset.mul_prod_erase factors Ideal.absNorm hP,
      Finset.prod_const, hcard, hprod_eq] at h1
    exact lt_irrefl _ h1
  have hspan_eq : Ideal.span {(q : 𝓞 K)} = ∏ P ∈ factors, P := by
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle_prod
    have hJnorm : Ideal.absNorm J = 1 := by
      have hm := congrArg Ideal.absNorm hJ
      rw [map_mul, map_prod, hnorm_span, hprod_eq] at hm
      have hpos : 0 < q ^ Module.finrank ℚ K := pow_pos hq.pos _
      exact Nat.eq_of_mul_eq_mul_left hpos (hm.symm.trans (mul_one _).symm)
    rw [hJ, Ideal.absNorm_eq_one_iff.mp hJnorm, Ideal.mul_top]
  have hequiv : ∀ P ∈ factors, Nonempty (ZMod q ≃+* (𝓞 K ⧸ P)) := by
    intro P hP
    haveI : P.IsMaximal := (hmem P hP).1
    haveI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    haveI : Fact q.Prime := ⟨hq⟩
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hq0 : (q : 𝓞 K) = 0 := by simpa [hbot] using (hmem P hP).2
      exact hq.ne_zero (by exact_mod_cast hq0)
    haveI : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp ((Finset.prod_ne_zero_iff.mp hprod_ne) P hP)
    haveI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hq_zero : ((q : ℕ) : 𝓞 K ⧸ P) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem P hP).2
    haveI : CharP (𝓞 K ⧸ P) q := (CharP.charP_iff_prime_eq_zero hq).mpr hq_zero
    let f : ZMod q →+* (𝓞 K ⧸ P) := ZMod.castHom (dvd_refl q) (𝓞 K ⧸ P)
    have hfinj : Function.Injective f := f.injective
    have hcard_eq : Fintype.card (ZMod q) = Fintype.card (𝓞 K ⧸ P) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card]; exact (hnorm_each P hP).symm
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
    exact ⟨RingEquiv.ofBijective f hfbij⟩
  exact ⟨hspan_eq, hnorm_each, hequiv, hpair⟩

end Erdos1207
