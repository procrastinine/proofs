module

public import Mbl.Localization.CofactorDecay

/-!
# A finite core protects a remote pair

When the contacts are at least as far from each tested site as the
sites are from one another, the full hopping power for their separation
survives arbitrary changes through the contacts. All exponential losses
depend on the size of the original core alone.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {A : Matrix I I ℝ} {G : Matrix J J 𝕜} {S : Finset I} {Λ g M δ η : ℝ}
    {x : I → ℝ} {i k : I} {e : I ↪ J} {d f : I → ℕ} {m : ℕ}

/-- A bound on the correlation of two old sites separated by at least
m steps. -/
theorem Regular.far {ha : A.IsHermitian} (hr : Regular (modeBasis ha x) δ)
    (hδ : 0 < δ) (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hi : d i = 0) (hk : m ≤ d k) :
    (modeBasis ha x).overlap i k ≤
      Fintype.card I * (loss (Fintype.card I) M δ * g ^ m) := by
  have hM := (abs_nonneg _).trans (hm i)
  exact (hr.overlap hδ h hd hg hg' hm hi k).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hg.le hg' hk) (loss_pos _ hM hδ).le) (Nat.cast_nonneg _))

theorem Regular.contact_sum {ha : A.IsHermitian} (hr : Regular (modeBasis ha x) δ)
    (hδ : 0 < δ) (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hi : d i = 0) (hs : ∀ j ∈ S, m ≤ d j) :
    ∑ j ∈ S, (modeBasis ha x).overlap i j ≤
      Fintype.card I * (Fintype.card I * (loss (Fintype.card I) M δ * g ^ m)) := by
  have hp := loss_pos (Fintype.card I) ((abs_nonneg _).trans (hm i)) hδ
  refine (Finset.sum_le_sum fun j hj => hr.far hδ h hd hg hg' hm hi (hs j hj)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) (by positivity)

/-- Explicit dependence on the old volume and the product lower bound. -/
def price (n : ℕ) (M δ Λ : ℝ) :=
  n * loss n M δ + 2 * Λ * (n : ℝ) ^ 3 * loss n M δ ^ 2

/-- A single good core works for all enlarged systems at once. The
new contact rows may be modified, including their entries to old sites. -/
theorem Regular.remote {ha : A.IsHermitian} (hr : Regular (modeBasis ha x) δ)
    (hδ : 0 < δ) (h : Hopping A g) (hd : OneStep A d) (hf : OneStep A f)
    (hg : 0 < g) (hg' : g ≤ 1) (hm : DiagonalBound A x M)
    (hi : d i = 0) (hk : f k = 0) (hik : m ≤ d k)
    (hs : ∀ j ∈ S, m ≤ d j ∧ m ≤ f j)
    (hΛ : 0 ≤ Λ) (hb : Boundary e (A + diagonal x) G S Λ) (V : Frame G) :
    V.overlap (e i) (e k) ≤ price (Fintype.card I) M δ Λ * g ^ m := by
  let U := modeBasis ha x
  have hM := (abs_nonneg _).trans (hm i)
  have hl := loss_pos (Fintype.card I) hM hδ
  have hk' := hr.separated hM (energy_bound h hg' hm _)
  refine (overlap_stability U V hb (ha.add (isHermitian_diagonal _)) hΛ
    (inv_pos.mpr hl) hk' i k).trans ?_
  have ht (j : I) : 0 ≤ total U j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp (j : I) : 0 ≤ ∑ l ∈ S, U.overlap j l :=
    Finset.sum_nonneg fun _ _ => U.overlap_nonneg _ _
  have h1 := hr.contact_sum hδ h hd hg hg' hm hi (fun j hj => (hs j hj).1)
  have h2 := hr.contact_sum hδ h hf hg hg' hm hk (fun j hj => (hs j hj).2)
  refine (add_le_add (hr.far hδ h hd hg hg' hm hi hik)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul h1 (total_le U k) (ht k) (by positivity))
      (mul_le_mul (total_le U i) h2 (hp k) (Nat.cast_nonneg _))) (by positivity))).trans_eq ?_
  rw [price, div_inv_eq_mul]
  ring

/-- Exponential price per site of the core for a product threshold
η to the power of the core size. -/
def growth (M η : ℝ) := 8 * ((2 * M + 2) / η) ^ 2

theorem growth_one (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ 1) :
    1 ≤ growth M η := by
  have hc : 1 ≤ (2 * M + 2) / η := (le_div_iff₀ hη).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc)

theorem price_le (n : ℕ) (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ 1) (hΛ : 0 ≤ Λ) :
    price n M (η ^ n) Λ ≤ (1 + 2 * Λ) * growth M η ^ n := by
  let c := (2 * M + 2) / η
  have hc : 1 ≤ c := (le_div_iff₀ hη).mpr (by linarith)
  have hc' := zero_le_one.trans hc
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have he : loss n M (η ^ n) = c ^ n := (div_pow _ _ _).symm
  rw [price, he, add_mul, one_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right hn (pow_nonneg hc' _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by change 2 * c ≤ 8 * c ^ 2; nlinarith) _
  · rw [mul_assoc (2 * Λ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3)
      (sq_nonneg _)).trans_eq ?_
    rw [pow_right_comm (2 : ℝ) n 3, pow_right_comm c n 2, ← mul_pow]
    norm_num [growth, c]

/-- With a geometric spectral threshold the uniform extension cost is
an exponential in the old volume, independent of the exterior volume. -/
theorem Regular.remote_geometric {ha : A.IsHermitian}
    (hr : Regular (modeBasis ha x) (η ^ Fintype.card I))
    (hη : 0 < η) (hη' : η ≤ 1) (h : Hopping A g) (hd : OneStep A d) (hf : OneStep A f)
    (hg : 0 < g) (hg' : g ≤ 1) (hm : DiagonalBound A x M)
    (hi : d i = 0) (hk : f k = 0) (hik : m ≤ d k)
    (hs : ∀ j ∈ S, m ≤ d j ∧ m ≤ f j)
    (hΛ : 0 ≤ Λ) (hb : Boundary e (A + diagonal x) G S Λ) (V : Frame G) :
    V.overlap (e i) (e k) ≤ (1 + 2 * Λ) * growth M η ^ Fintype.card I * g ^ m :=
  (hr.remote (pow_pos hη _) h hd hf hg hg' hm hi hk hik hs hΛ hb V).trans
    (mul_le_mul_of_nonneg_right (price_le _ ((abs_nonneg _).trans (hm i)) hη hη' hΛ)
      (pow_nonneg hg.le _))

end Extension

end Mbl.Localization
