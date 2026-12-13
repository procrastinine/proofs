module

public import Quench.Measurement.Identification
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp

/-!
# Recovering a preparation on an infinite chain

For a symmetric envelope with uniformly summable second moment, tent
cutoffs on the integers have a quantitative Dirichlet energy bound. This
removes the cutoff hypothesis in the identification theorem for chains.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Identification


namespace Cutoff

variable {ι : Type*}

/-- A Dirichlet sum can be estimated by the sum over rows in the support
of the cutoff, at cost at most a factor two for pairs leaving the support. -/
theorem cost_majorant (w : Cutoff ι) {K L : ι → ι → ℝ} {B : ℝ}
    (pos : ∀ i j, 0 ≤ K i j) (symm : ∀ i j, K i j = K j i)
    (hle : ∀ i j, w.cost K (i,j) ≤ L i j)
    (hr : ∀ i, Summable (L i)) (hb : ∀ i, ∑' j, L i j ≤ B) :
    Summable (w.cost K) ∧ w.energy K ≤ 2 * (w.cells.card : ℝ) * B := by
  classical
  have hp (p : ι × ι) : 0 ≤ w.cost K p := mul_nonneg (pos _ _) (sq_nonneg _)
  let g : ι × ι → ℝ := fun p => if p.1 ∈ w.cells then L p.1 p.2 else 0
  have gp (i j : ι) : 0 ≤ g (i,j) := by
    simp only [g]
    split
    · exact (hp _).trans (hle i j)
    · exact le_rfl
  have gr (i : ι) : Summable (fun j => g (i,j)) := by
    by_cases h : i ∈ w.cells <;> simp [g,h,hr]
  obtain ⟨hg,hgs⟩ := w.sum_rows gr (fun i hi j => by simp [g,hi])
  have hgt : Summable (fun p => g (Prod.swap p)) :=
    (Equiv.prodComm ι ι).summable_iff.mpr hg
  have hle' (p : ι × ι) : w.cost K p ≤ g p + g p.swap := by
    rcases p with ⟨i,j⟩
    by_cases hi : i ∈ w.cells
    · exact le_add_of_le_of_nonneg (by simpa [g,hi] using hle i j) (gp j i)
    by_cases hj : j ∈ w.cells
    · apply le_add_of_nonneg_of_le (gp i j)
      have h : w.cost K (i,j) = w.cost K (j,i) := by
        simp only [cost, symm i j]
        ring
      rw [h]
      simpa [g,hj] using hle j i
    simp [cost,g,hi,hj,w.outside i hi,w.outside j hj]
  have hsum := hg.add hgt
  have hx : Summable (w.cost K) := Summable.of_nonneg_of_le hp hle' hsum
  refine ⟨hx, (hx.tsum_le_tsum hle' hsum).trans ?_⟩
  have he : (∑' p, g (Prod.swap p)) = ∑' p, g p := (Equiv.prodComm ι ι).tsum_eq g
  rw [hg.tsum_add hgt, he, ← two_mul, mul_assoc, hgs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => by simpa [g,hi] using hb i

end Cutoff

/-- A tent of radius n + 1. -/
def tent (n : ℕ) : Cutoff ℤ where
  cells := Icc (-(n:ℤ)) n
  f := fun i => max (1 - |(i:ℝ)| / ((n:ℝ)+1)) 0
  range i := by
    refine ⟨le_max_right _ _, max_le (sub_le_self _ ?_) zero_le_one⟩
    positivity
  outside i hi := by
    have h : (n:ℤ)+1 ≤ |i| := by
      rw [mem_Icc] at hi
      have hi' := le_abs_self i
      have hi'' := neg_le_abs i
      omega
    have he : (n:ℝ)+1 ≤ |(i:ℝ)| := by exact_mod_cast h
    exact max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity)).mpr he))

theorem tent_lipschitz (n : ℕ) (i j : ℤ) :
    |(tent n).f j - (tent n).f i| ≤ |(j:ℝ) - i| / ((n:ℝ) + 1) := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1)]
  rw [abs_sub_comm (j:ℝ)]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)

theorem tent_limit (i : ℤ) : Tendsto (fun n => (tent n).f i) atTop (𝓝 1) := by
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |(i:ℝ)|
  simpa [tent, div_eq_mul_inv] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub he).max (tendsto_const_nhds (x := (0:ℝ)))

def moment (K : ℤ → ℤ → ℝ) (i j : ℤ) := K i j * ((j:ℝ) - i)^2

/-- The estimate uses only the second moment of the envelope. -/
theorem tent_energy {K : ℤ → ℤ → ℝ} {B : ℝ}
    (hp : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, Summable (moment K i)) (hb : ∀ i, ∑' j, moment K i j ≤ B)
    (n : ℕ) : Summable ((tent n).cost K) ∧
    (tent n).energy K ≤ 4 * B / ((n:ℝ)+1) := by
  have hle (i j : ℤ) : (tent n).cost K (i,j) ≤ moment K i j / ((n:ℝ)+1)^2 := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) (tent_lipschitz n i j) 2
    rw [div_pow, sq_abs, sq_abs] at hx
    unfold moment Cutoff.cost
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (hp _ _)
  have hh := (tent n).cost_majorant hp hs hle
    (fun i => (hr i).div_const _) (fun i => by
      rw [tsum_div_const]
      exact div_le_div_of_nonneg_right (hb i) (by positivity))
  have hB : 0 ≤ B := (tsum_nonneg fun j => mul_nonneg (hp 0 j) (sq_nonneg _)).trans (hb 0)
  have hc : (tent n).cells.card = 2*n+1 := by
    rw [tent, Int.card_Icc]
    omega
  refine ⟨hh.1, hh.2.trans ?_⟩
  rw [hc]
  push_cast
  field_simp
  linarith


def chain {K : ℤ → ℤ → ℝ} {B : ℝ}
    (hp : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, Summable (moment K i)) (hb : ∀ i, ∑' j, moment K i j ≤ B) :
    Exhaustion ℤ K where
  w := tent
  covers := tent_limit
  summable n := (tent_energy hp hs hr hb n).1
  small := by
    have h : Tendsto (fun n : ℕ => 4 * B / ((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * B)
    exact squeeze_zero (fun _ => tsum_nonneg (fun _ => mul_nonneg (hp _ _) (sq_nonneg _)))
      (fun n => (tent_energy hp hs hr hb n).2) h

/-- Sources may differ on every cell of the chain. The local measurements
agree at one pair of finite strengths and the susceptibility test uses only
one prescribed reference state. -/
theorem identify_chain {α σ : Type*} {x y : α} {K : ℤ → ℤ → ℝ} {B : ℝ}
    (hp : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, Summable (moment K i)) (hb : ∀ i, ∑' j, moment K i j ≤ B)
    {s : Segment ℤ} (p : Preparation s (chain hp hs hr hb))
    (hk : ∀ i j, |s.H 1 i j| ≤ K i j) (χ : σ → ℝ)
    (test : ∀ v, Nonempty (ReferenceTest p (χ v)))
    (separate : (∀ v, χ v = 0) → x = y)
    (agree : ∀ i, s.read i 1 = s.read i 0) : x = y :=
  identify p hk χ test separate agree

end Quench.Identification
