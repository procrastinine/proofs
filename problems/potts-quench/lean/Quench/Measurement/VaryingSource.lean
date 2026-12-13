module

public import Quench.Measurement.ResponseLine
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Susceptibility at a spatially varying preparation

If the response is flat along a line of sources, local Taylor bounds and
reciprocity control the pressure of a spatially tapered profile by the
Dirichlet energy of the taper.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Identification

variable {ι : Type*}

namespace Cutoff

variable (w : Cutoff ι)

theorem rows_le {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hk : Summable (w.cost K)) :
    (∑ i ∈ w.cells, ∑' j, w.cost K (i,j)) ≤ w.energy K := by
  unfold energy
  rw [hk.tsum_prod]
  exact hk.prod.sum_le_tsum _ fun i _ =>
    tsum_nonneg fun j => mul_nonneg (hK i j) (sq_nonneg _)

theorem cancellation_mul {K D : ι → ι → ℝ} {C : ℝ} (hk : Summable (w.cost K))
    (hr : ∀ i, Summable (D i))
    (hd : ∀ i ∉ w.cells, ∀ j, D i j = 0)
    (hl : ∀ i j, |D i j - D j i| ≤ C * K i j * |w.f j - w.f i|) :
    2 * |∑ i ∈ w.cells, ∑' j, D i j * (w.f j - w.f i)| ≤ C * w.energy K := by
  have he : w.cost (fun i j => C * K i j) = fun p => C * w.cost K p := by
    funext p
    simp [cost, mul_assoc]
  have hk' : Summable (w.cost (fun i j => C * K i j)) := by rw [he]; exact hk.mul_left _
  have h := w.cancellation hk' hr hd hl
  rwa [energy, he, tsum_mul_left] at h

end Cutoff

/-- Taylor expansion about the constant background passing through each cell.
The matrix M x uses a constant strength x. The factor from differentiating
the total change of strength is included in M. -/
structure LocalExpansion (w : Cutoff ι) (K : ι → ι → ℝ) (C : ℝ) (r : ι → ℝ) where
  M : ℝ → ι → ι → ℝ
  row : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i, Summable (M x i)
  symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i j, M x i j = M x j i
  lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
    |x * M x i j - y * M y i j| ≤ C * K i j * |y-x|
  remainder : ∀ i, |r i - ∑' j, M (w.f i) i j * (w.f j - w.f i)| ≤
    C * ∑' j, w.cost K (i,j)

theorem LocalExpansion.bound {w : Cutoff ι} {K : ι → ι → ℝ} {C : ℝ} {r : ι → ℝ}
    (d : LocalExpansion w K C r) (hK : ∀ i j, 0 ≤ K i j)
    (hk : Summable (w.cost K)) (hc : 0 ≤ C) :
    |∑ i ∈ w.cells, w.f i * r i| ≤ 2 * C * w.energy K := by
  let D : ι → ι → ℝ := fun i j => w.f i * d.M (w.f i) i j
  have hrow (i : ι) : Summable (D i) := (d.row _ (w.range i) i).mul_left _
  have hi := w.cancellation_mul (K := K) (C := C) hk hrow
    (fun i hi j => by simp [D, w.outside i hi])
    (fun i j => by
      unfold D
      rw [d.symm _ (w.range j) j i]
      exact d.lip _ (w.range i) _ (w.range j) i j)
  let L (i : ι) := ∑' j, D i j * (w.f j - w.f i)
  have hest (i : ι) : |w.f i * r i - L i| ≤ C * ∑' j, w.cost K (i,j) := by
    unfold L D
    simp_rw [mul_assoc, tsum_mul_left]
    rw [← mul_sub, abs_mul, abs_of_nonneg (w.range i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.range i).2).trans (d.remainder i)
  have hh : |(∑ i ∈ w.cells, w.f i * r i) - ∑ i ∈ w.cells, L i| ≤ C * w.energy K := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (sum_le_sum (fun i _ => hest i))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (w.rows_le hK hk) hc
  change 2 * |∑ i ∈ w.cells, L i| ≤ _ at hi
  have h := abs_sub_abs_le_abs_sub (∑ i ∈ w.cells, w.f i * r i) (∑ i ∈ w.cells, L i)
  linarith [abs_nonneg (∑ i ∈ w.cells, L i)]


/-- The pressure is centred by subtracting the linear response at zero. -/
structure Preparation (s : Segment ι) {K : ι → ι → ℝ} (u : Exhaustion ι K) where
  pressure : ℕ → ℝ → ℝ
  value : ℕ → ℝ → ι → ℝ
  zero : ∀ n, pressure n 0 = 0
  derivative : ∀ n a, HasDerivAt (pressure n)
    (∑ i ∈ (u.w n).cells, (u.w n).f i * (value n a i - s.read i 0)) a
  expansion : ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (a : ℝ), |a| ≤ A → Nonempty (LocalExpansion (u.w n) K C
      (fun i => value n a i - s.read i (a * (u.w n).f i)))

theorem Preparation.flat {s : Segment ι} {K : ι → ι → ℝ} {u : Exhaustion ι K}
    (p : Preparation s u) (hk : ∀ i j, |s.H 1 i j| ≤ K i j)
    (he : ∀ i, s.read i 1 = s.read i 0) (a : ℝ) :
    Tendsto (fun n => p.pressure n a) atTop (𝓝 0) := by
  have hs := s.constant u hk he
  obtain ⟨C,hc,h⟩ := p.expansion |a| (abs_nonneg a)
  have hK (i j : ι) : 0 ≤ K i j := (abs_nonneg _).trans (hk i j)
  have hb (n : ℕ) : |p.pressure n a| ≤ 2 * C * (u.w n).energy K * |a| := by
    have hm := (convex_Icc (-|a|) |a|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (p.derivative n x).hasDerivWithinAt)
      (C := 2 * C * (u.w n).energy K)
      (fun x hx => by
        obtain ⟨d⟩ := h n x (abs_le.mpr hx)
        have hd := d.bound hK (u.summable n) hc
        simp_rw [hs] at hd
        rw [Real.norm_eq_abs]
        exact hd)
      (show (0 : ℝ) ∈ Set.Icc (-|a|) |a| from abs_le.mp (by simp))
      (show a ∈ Set.Icc (-|a|) |a| from abs_le.mp le_rfl)
    simpa [p.zero] using hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) hb
    (by simpa using (u.small.const_mul (2 * C)).mul_const |a|)

end Quench.Identification
