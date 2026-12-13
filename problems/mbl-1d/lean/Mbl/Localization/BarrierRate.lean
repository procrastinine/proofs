module

public import Mbl.Localization.SharpBarrier
public import Mbl.Localization.SharpIntervals

/-!
# Near-optimal correlation input for an exchange segment

A single spectral-product test on a segment controls every correlation
between contacts separated by at least a quarter of its length. The
resulting current bound has the power (1−ε)/2 of the hopping per unit
of separation. The probability estimate can be multiplied by the
probability of an arbitrary event fixed by the fields of the segment.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory
open scoped ENNReal

open Mbl.Probability Mbl.Jacobi

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    {p : I → ℤ} {L R : Finset I} {a b : ℤ}
    {g M ρ β s ε : ℝ} {x : I → ℝ}

namespace Extension

/-- No enlargement is needed when the tested pair already spans a
fixed fraction of the old system. -/
theorem Regular.sharp_pair {ha : A.IsHermitian}
    (hr : Regular (modeBasis ha x) ((g ^ (ε / 16)) ^ Fintype.card I))
    (hp : PathMatrix p A) (h : Hopping A g) (hg : 0 < g) (hε : 0 < ε)
    (hw : Weak M ρ β s ε g) (hm : DiagonalBound A x M)
    (i j : I) (hn : Fintype.card I ≤ 4 * distance p i j) :
    (modeBasis ha x).overlap i j ≤ (g ^ (1 - ε)) ^ distance p i j := by
  let η := g ^ (ε / 16)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := Real.rpow_le_one hg.le hw.one (by positivity)
  have hM := (abs_nonneg _).trans (hm i)
  have hb := price_le (Fintype.card I) hM hη hη' (le_refl (0 : ℝ))
  simp only [price, mul_zero, zero_mul, add_zero, one_mul] at hb
  refine (hr.overlap (by positivity) h (hp.oneStep i) hg hw.one hm
    (distance_self _ _) j).trans ?_
  rw [← mul_assoc]
  have ht := hb.trans (pow_le_pow_right₀ (growth_one hM hη hη') hn)
  rw [pow_mul] at ht
  refine (mul_le_mul_of_nonneg_right ht (pow_nonneg hg.le _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 3))
    (hw.spatial_rate hg)

end Extension

namespace Bridge

open Extension

/-- Geometric sum of square roots of the correlations between contacts
at distance d. -/
def contactCost (g ε : ℝ) (d : ℕ) := across (g ^ ((1 - ε) / 2)) d

theorem split_of_product (ha : A.IsHermitian) (hp : Function.Injective p)
    (hpath : PathMatrix p A) (h : Hopping A g) (hg : 0 < g) (hε : 0 < ε)
    (hw : Weak M ρ β s ε g) (hq : g ^ ((1 - ε) / 2) < 1)
    (hM : 0 ≤ M) (hm : DiagonalBound A x M)
    (he : Ends p L R) (hd : Gap p L R a b) (hn : Fintype.card I ≤ 4 * (b - a).toNat)
    (hr : ¬ SmallProduct ha (M + 1) ((g ^ (ε / 16)) ^ Fintype.card I) x) :
    let w := contactCost g ε (b - a).toNat
    HasSplit L R (Spin.exchange (A + diagonal x))
      (storage (Fintype.card I) (M + 1) w) (currentLimit (M + 1) w) := by
  let q := g ^ ((1 - ε) / 2)
  have hq' : 0 ≤ q := by unfold q; positivity
  have hreg := regular_of_product ha h hw.one hm hr
  refine balanced_split hp he (Spin.path_diagonal hpath x) (ha.add (isHermitian_diagonal _))
    (by positivity) (Extension.energy_bound h hw.one hm (modeBasis ha x))
    (W := fun i j => q ^ distance p i j) (fun i j => by positivity) ?_ (hd.sum hp hq' hq)
  intro i hi j hj
  have hn' : Fintype.card I ≤ 4 * distance p i j := by
    rw [hd.dist hi hj]
    omega
  have hq2 : q ^ 2 = g ^ (1 - ε) := by
    unfold q
    rw [← Real.rpow_mul_natCast hg.le]
    congr 1
    norm_num
  rw [pow_right_comm, hq2]
  exact hreg.sharp_pair hpath h hg hε hw hm i j hn'

/-- Simultaneous through all allowed external attachments. Only the
fields of this segment require conditional concentration. Conditioning
on a further event outside it incurs no loss. -/
theorem sharp_barrier_inter {J : Type*} [DecidableEq J] {μ : Measure (J → ℝ)}
    [IsFiniteMeasure μ] (e : I ↪ J) (ha : A.IsHermitian) (hp : Function.Injective p)
    (hpath : PathMatrix p A) (h : Hopping A g)
    (hμ : ∀ i, ConditionalBound μ (e i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g) (hq : g ^ ((1 - ε) / 2) < 1)
    (hM : 0 ≤ M) (he : Ends p L R) (hd : Gap p L R a b)
    (hn : Fintype.card I ≤ 4 * (b - a).toNat)
    {B : Set (J → ℝ)} (hB : MeasurableSet B)
    (hfix : ∀ x i t, Function.update x (e i) t ∈ B ↔ x ∈ B) :
    let w := contactCost g ε (b - a).toNat
    μ ({x | DiagonalBound A (x ∘ e) M ∧
      ¬ HasSplit L R (Spin.exchange (A + diagonal (x ∘ e)))
        (storage (Fintype.card I) (M + 1) w) (currentLimit (M + 1) w)} ∩ B) ≤
      ENNReal.ofReal ((g ^ (ε * s * β / 32)) ^ Fintype.card I) * μ B := by
  let η := g ^ (ε / 16)
  have hη : 0 < η := by unfold η; positivity
  have hr := productRate_nonneg hM hρ hsβ hη.le
  have ht := (le_mul_of_one_le_left hr (by norm_num : (1 : ℝ) ≤ 4)).trans (hw.failure_rate hg)
  refine (measure_mono ?_).trans
    ((core_inter e ha hμ hρ hs.le hsβ hβ hM hη hB hfix).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr ht _)) _))
  rintro y ⟨⟨hm, hu⟩, hy⟩
  refine ⟨?_, hy⟩
  exact by_contra fun hr' =>
    hu (split_of_product ha hp hpath h hg hε hw hq hM hm he hd hn hr')

end Bridge

end Mbl.Localization
