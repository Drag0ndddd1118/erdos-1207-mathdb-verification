import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions and elementary geometry for Erdős Problem #1207 (`JSP-001012`)

The definitions `Set.Triplewise`, `IsIsosceles`, `Set.IsIsoscelesFree`, and `Erdos1207.P`
match `FormalConjectures/ErdosProblems/1207.lean` and `FormalConjecturesForMathlib` verbatim.
We also prove:
- non-vacuity and sanity bounds (`Erdos1207.one_le_P`, `Erdos1207.P_le_self`, `Erdos1207.P_one`),
- isometric embedding `ℝ^2 ↪ ℝ^d` (`d ≥ 2`) giving `Erdos1207.P_le_P_two`,
- repeated-distance multiplicity bound for isosceles-free planar point sets
  (`Erdos1207.card_const_dist_le_card_of_isIsoscelesFree`).
-/

open Filter

namespace Erdos1207

scoped[Erdos1207] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- `TriplewiseOn s r` holds when `r x y z` holds for every triple of pairwise distinct
elements of `s`. Matches `FormalConjecturesForMathlib.Data.Set.Triplewise`. -/
def TriplewiseOn {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- Three points form an isosceles triangle (including degenerate equally spaced
collinear triples) if some two of the three pairwise distances are equal. -/
def IsIsoscelesPt {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

/-- A set is isosceles-free if no three distinct points in it form an isosceles triangle. -/
def IsIsoscelesFreeSet {α : Type*} [Dist α] (A : Set α) : Prop :=
  TriplewiseOn A fun x y z ↦ ¬ IsIsoscelesPt x y z

theorem IsIsoscelesFreeSet.mono {α : Type*} [Dist α] {s t : Set α} (h : t ⊆ s)
    (hs : IsIsoscelesFreeSet s) : IsIsoscelesFreeSet t :=
  fun _ hx _ hy _ hz hxy hyz hxz => hs (h hx) (h hy) (h hz) hxy hyz hxz

/-- `P d n` is the largest number `m` such that every set of `n` points in `ℝ^d` has an
isosceles-free subset of size at least `m`. -/
noncomputable def P (d n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧
    m = sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k}}

/-- The set of cardinalities of isosceles-free subsets of a finite set `S` is bounded above
by `S.card`. -/
lemma isIsoscelesFree_card_bddAbove {d : ℕ} (S : Finset (ℝ^d)) :
    BddAbove {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k} :=
  ⟨S.card, by rintro k ⟨A, hAS, _, rfl⟩; exact Finset.card_le_card hAS⟩

/-- Every singleton subset is vacuously isosceles-free. -/
lemma singleton_isIsoscelesFree {α : Type*} [Dist α] (x : α) :
    IsIsoscelesFreeSet (({x} : Finset α) : Set α) := by
  intro a ha b hb _ _ hab _ _
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- There exists an `n`-element finite subset of `ℝ^d` for every `d ≥ 1` and `n : ℕ`. -/
lemma exists_finset_card_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ S : Finset (ℝ^d), S.card = n := by
  let f : ℕ → ℝ^d := fun k => WithLp.toLp 2 (fun i : Fin d => if i.1 = 0 then (k : ℝ) else 0)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 := congrArg (fun x : ℝ^d => x.ofLp ⟨0, hd⟩) hab
    simp [f] at h0
    exact_mod_cast h0
  refine ⟨(Finset.range n).image f, ?_⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_range]

/-- The defining set of `P d n` is nonempty whenever `d ≥ 1`. -/
lemma P_set_nonempty {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧
      m = sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k}}.Nonempty := by
  obtain ⟨S, hS⟩ := exists_finset_card_eq hd n
  exact ⟨_, S, hS, rfl⟩

/-- Non-vacuity lower bound: for `d ≥ 1` and `n ≥ 1`, `1 ≤ P d n`. -/
theorem one_le_P {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) : 1 ≤ P d n := by
  unfold P
  refine le_csInf (P_set_nonempty hd n) ?_
  rintro m ⟨S, hS, rfl⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  refine le_csSup (isIsoscelesFree_card_bddAbove S) ?_
  refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, singleton_isIsoscelesFree x, ?_⟩
  simp

/-- Sanity upper bound: `P d n ≤ n` whenever `d ≥ 1`. -/
theorem P_le_self {d n : ℕ} (hd : 1 ≤ d) : P d n ≤ n := by
  obtain ⟨S, hS⟩ := exists_finset_card_eq hd n
  have hmem : sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k} ∈
      {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧
        m = sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k}} :=
    ⟨S, hS, rfl⟩
  calc P d n
      ≤ sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k} :=
        Nat.sInf_le hmem
    _ ≤ n := by
        rw [← hS]
        refine csSup_le ⟨0, ∅, Finset.empty_subset S, ?_, rfl⟩ ?_
        · simp [IsIsoscelesFreeSet, TriplewiseOn]
        · rintro k ⟨A, hAS, _, rfl⟩; exact Finset.card_le_card hAS

/-- Exact small-case non-vacuity check: `P d 1 = 1` for every `d ≥ 1`. -/
theorem P_one {d : ℕ} (hd : 1 ≤ d) : P d 1 = 1 :=
  le_antisymm (P_le_self hd) (one_le_P hd le_rfl)

/-- Upper bound criterion for `P d n`: a single `n`-point witness set `S ⊆ ℝ^d` whose
isosceles-free subsets all have size `≤ B` implies `P d n ≤ B`. -/
lemma P_le_of_witness {d n B : ℕ} (S : Finset (ℝ^d)) (hS : S.card = n)
    (hB : ∀ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) → A.card ≤ B) :
    P d n ≤ B := by
  have hmem : sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k} ∈
      {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧
        m = sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k}} :=
    ⟨S, hS, rfl⟩
  refine (Nat.sInf_le hmem).trans ?_
  refine csSup_le ⟨0, ∅, Finset.empty_subset S, ?_, rfl⟩ ?_
  · simp [IsIsoscelesFreeSet, TriplewiseOn]
  · rintro k ⟨A, hAS, hFree, rfl⟩; exact hB A hAS hFree

/-- Canonical zero-padding embedding `ℝ^2 ↪ ℝ^d` for `d ≥ 2`. -/
def embed2 {d : ℕ} (x : ℝ^2) : ℝ^d :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.1 < 2 then x.ofLp ⟨i.1, h⟩ else 0)

/-- `embed2` preserves Euclidean distances for every `d ≥ 2`. -/
lemma isometry_embed2 {d : ℕ} (hd : 2 ≤ d) : Isometry (embed2 (d := d)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [EuclideanSpace.dist_eq, embed2]
  congr 1
  have hsum :
      (∑ i : Fin d, dist (if h : i.1 < 2 then x.ofLp ⟨i.1, h⟩ else 0)
        (if h : i.1 < 2 then y.ofLp ⟨i.1, h⟩ else 0) ^ 2) =
      ∑ j : Fin 2, dist (x.ofLp j) (y.ofLp j) ^ 2 := by
    let e : Fin 2 → Fin d := fun j => ⟨j.1, lt_of_lt_of_le j.2 hd⟩
    have he : Function.Injective e := fun a b h => Fin.ext (by simpa [e] using congrArg Fin.val h)
    calc (∑ i : Fin d, dist (if h : i.1 < 2 then x.ofLp ⟨i.1, h⟩ else 0)
            (if h : i.1 < 2 then y.ofLp ⟨i.1, h⟩ else 0) ^ 2)
        = ∑ i ∈ Finset.univ.image e,
            dist (if h : i.1 < 2 then x.ofLp ⟨i.1, h⟩ else 0)
              (if h : i.1 < 2 then y.ofLp ⟨i.1, h⟩ else 0) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have hnot : ¬ i.1 < 2 := fun hlt =>
              hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hnot]
      _ = ∑ j : Fin 2,
            dist (if h : (e j).1 < 2 then x.ofLp ⟨(e j).1, h⟩ else 0)
              (if h : (e j).1 < 2 then y.ofLp ⟨(e j).1, h⟩ else 0) ^ 2 :=
            Finset.sum_image (fun a _ b _ h => he h)
      _ = ∑ j : Fin 2, dist (x.ofLp j) (y.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [e, j.2]
  exact hsum

/-- Isometric embedding `ℝ^2 ↪ ℝ^d` implies `P d n ≤ P 2 n` for all `d ≥ 2` and `n : ℕ`. -/
theorem P_le_P_two {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : P d n ≤ P 2 n := by
  classical
  have hiso : Isometry (embed2 (d := d)) := isometry_embed2 hd
  have hinj : Function.Injective (embed2 (d := d)) := hiso.injective
  unfold P
  refine le_csInf (P_set_nonempty (by omega : 1 ≤ 2) n) ?_
  rintro m ⟨S, hS, rfl⟩
  let S' : Finset (ℝ^d) := S.image (embed2 (d := d))
  have hS' : S'.card = n := by rw [Finset.card_image_of_injective _ hinj, hS]
  have hmem : sSup {k : ℕ | ∃ A ⊆ S', IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k} ∈
      {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧
        m = sSup {k : ℕ | ∃ A ⊆ S, IsIsoscelesFreeSet (A : Set (ℝ^d)) ∧ A.card = k}} :=
    ⟨S', hS', rfl⟩
  refine (Nat.sInf_le hmem).trans ?_
  refine csSup_le ⟨0, ∅, Finset.empty_subset S', ?_, rfl⟩ ?_
  · simp [IsIsoscelesFreeSet, TriplewiseOn]
  · rintro k ⟨A', hA'S', hFree', rfl⟩
    let A : Finset (ℝ^2) := S.filter (fun x => embed2 (d := d) x ∈ A')
    have hAS : A ⊆ S := Finset.filter_subset _ S
    have hcard : A.card = A'.card := by
      have himg : A.image (embed2 (d := d)) = A' := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hx).2
        · intro hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hA'S' hy)
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hy⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hinj]
    have hFree : IsIsoscelesFreeSet (A : Set (ℝ^2)) := by
      intro x hx y hy z hz hxy hyz hxz hiso'
      have hx' : embed2 (d := d) x ∈ (A' : Set (ℝ^d)) := (Finset.mem_filter.mp hx).2
      have hy' : embed2 (d := d) y ∈ (A' : Set (ℝ^d)) := (Finset.mem_filter.mp hy).2
      have hz' : embed2 (d := d) z ∈ (A' : Set (ℝ^d)) := (Finset.mem_filter.mp hz).2
      apply hFree' hx' hy' hz' (hinj.ne hxy) (hinj.ne hyz) (hinj.ne hxz)
      rcases hiso' with h | h | h
      · exact Or.inl (by simpa [hiso.dist_eq] using h)
      · exact Or.inr (Or.inl (by simpa [hiso.dist_eq] using h))
      · exact Or.inr (Or.inr (by simpa [hiso.dist_eq] using h))
    exact le_csSup (isIsoscelesFree_card_bddAbove S) ⟨A, hAS, hFree, hcard⟩

/-- If `A ⊆ ℝ^2` is isosceles-free, any set `T` of ordered distinct pairs in `A` realizing
a single fixed distance `r` has cardinality at most `A.card`. -/
lemma card_const_dist_le_card_of_isIsoscelesFree
    (A : Finset (ℝ^2)) (hFree : IsIsoscelesFreeSet (A : Set (ℝ^2)))
    (T : Finset (ℝ^2 × ℝ^2)) (hT : T ⊆ A.offDiag)
    (r : ℝ) (hr : ∀ p ∈ T, dist p.1 p.2 = r) :
    T.card ≤ A.card := by
  classical
  have hmaps : (T.image Prod.fst) ⊆ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_offDiag.mp (hT hp)).1
  have hinj : Set.InjOn Prod.fst (T : Set (ℝ^2 × ℝ^2)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have h1 := Finset.mem_offDiag.mp (hT hp₁)
    have h2 := Finset.mem_offDiag.mp (hT hp₂)
    have hfst : p₁.1 = p₂.1 := heq
    have hsnd : p₁.2 ≠ p₂.2 := fun hs => hne (Prod.ext hfst hs)
    have hr1 : dist p₁.1 p₁.2 = r := hr p₁ hp₁
    have hr2 : dist p₁.1 p₂.2 = r := by simpa [hfst] using hr p₂ hp₂
    have ha : p₁.1 ∈ (A : Set (ℝ^2)) := h1.1
    have hb1 : p₁.2 ∈ (A : Set (ℝ^2)) := h1.2.1
    have hb2 : p₂.2 ∈ (A : Set (ℝ^2)) := by simpa [hfst] using h2.2.1
    apply hFree ha hb1 hb2 h1.2.2 hsnd (by simpa [hfst] using h2.2.2)
    exact Or.inr (Or.inr (by rw [dist_comm p₂.2 p₁.1, hr2, hr1]))
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hmaps

/-- Squared Euclidean distance on `ℝ^2`. -/
lemma dist_sq_eq_coords (x y : ℝ^2) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

end Erdos1207
