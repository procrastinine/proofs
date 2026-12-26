import Kpz.ThermalRegister.GradedBlocks

/-!
# Absorption by logarithmic drift

Only a one-sided multiplicative bound on the change of the shifted
Casimir is needed. The drift and the second moment about the current
value control the expected decrease of its logarithm.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Real Kpz.LaxFamily Kpz.Rows

namespace Kpz.ThermalRegister

namespace Casimir

variable {ι : Type} [Fintype ι] {p : ι → ι → ℝ} {c : ι → ℝ}
  {s b B L D : ℝ}

def drift (p : ι → ι → ℝ) (c : ι → ℝ) (i : ι) :=
  ∑ j, p i j * (c j - c i)

def second (p : ι → ι → ℝ) (c : ι → ℝ) (i : ι) :=
  ∑ j, p i j * (c j - c i)^2

lemma log_quadratic {x : ℝ} (hx : 0 < x) (hL : 1 ≤ L) (hb : x ≤ L) :
    log x ≤ x - 1 - (x-1)^2 / (L+1)^2 := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have ht := Real.sq_sqrt hx.le
  have hs : sqrt x ≤ L := (Real.sqrt_le_iff.mpr ⟨hl.le, hb.trans (le_self_pow₀ hL (by decide))⟩)
  have he : (x-1)^2 / (L+1)^2 ≤ (sqrt x-1)^2 := by
    rw [div_le_iff₀ (by positivity), show x-1 = (sqrt x-1)*(sqrt x+1) by nlinarith, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (sq_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx),Real.log_sqrt hx.le]

lemma log_compare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : 1 ≤ L) (hb : 1+y ≤ L*(1+x)) :
    log (1+y) - log (1+x) ≤
      (y-x)/(1+x) - (y-x)^2/((L+1)^2*(1+x)^2) := by
  have ha : 0 < 1+x := by positivity
  have hc : 0 < 1+y := by positivity
  have hl := log_quadratic (div_pos hc ha) hL ((div_le_iff₀ ha).mpr hb)
  rw [Real.log_div hc.ne' ha.ne', div_sub_one ha.ne', add_sub_add_left_eq_sub,
    div_pow, ← div_mul_eq_div_div, mul_comm ((1+x)^2)] at hl
  exact hl

lemma log_row (hL : 1 ≤ L) (hc : ∀ i, 0 ≤ c i)
    (i : ι) (hp : ∀ j, 0 ≤ p i j) (hrow : ∑ j, p i j = 1)
    (hb : ∀ j, p i j ≠ 0 → 1+c j ≤ L*(1+c i)) :
    (∑ j, p i j * log (1+c j)) - log (1+c i) ≤
      drift p c i / (1+c i) - second p c i / ((L+1)^2*(1+c i)^2) := by
  conv_lhs =>
    rhs
    rw [← one_mul (log _), ← hrow, Finset.sum_mul, hrow]
  rw [← sum_sub_distrib, drift, second, Finset.sum_div, Finset.sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases he : p i j = 0
  · simp [he]
  simp only [← mul_sub, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (log_compare (hc i) (hc j) hL (hb j he)) (hp j)

/-- A local sufficient condition at one nonscalar sector. -/
def Decrease (p : ι → ι → ℝ) (c : ι → ℝ) (L D : ℝ) (i : ι) : Prop :=
  drift p c i ≤ -D * (1+c i) ∨
    drift p c i ≤ D * (1+c i) ∧ 2*D * ((L+1)^2*(1+c i)^2) ≤ second p c i

lemma Decrease.log {i : ι} (h : Decrease p c L D i) (hL : 1 ≤ L) (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ j, 0 ≤ p i j) (hrow : ∑ j, p i j = 1)
    (hb : ∀ j, p i j ≠ 0 → 1+c j ≤ L*(1+c i)) :
    D + ∑ j, p i j * Real.log (1+c j) ≤ Real.log (1+c i) := by
  have hl := log_row hL hc i hp hrow hb
  have hx : 0 < 1+c i := by linarith [hc i]
  have hq : 0 < (L+1)^2*(1+c i)^2 := by
    have : 0 < L := by linarith
    positivity
  rcases h with h | ⟨h₁,h₂⟩
  · have hs : 0 ≤ second p c i := sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)
    linarith [(div_le_iff₀ hx).mpr h, div_nonneg hs hq.le]
  linarith [(div_le_iff₀ hx).mpr h₁, (le_div_iff₀ hq).mpr h₂]

variable {N d : ℕ} {S : Setting N d} {α : Type}
  [Fintype α] [DecidableEq α] [Nonempty α] [NeZero d]
  {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T} {R : Gate α d}
  {e : Fin (Sec.k+1) → ℝ} {M : ℝ}

def chain (Sec : LaxData.Sectors A.T) (R : Gate α d) (i j : Fin (Sec.k+1)) :=
  LaxData.pjl R.R (Sec.P i) (Sec.P j)

theorem absorbs_both {R' : Gate α d} (hD : 0 < D) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hz : e 0 = 0) (hc : ∀ i, 0 ≤ e i) (hb : ∀ i, log (1+e i) ≤ M*D)
    (hj : ∀ i j, chain (A:=A) Sec R i j ≠ 0 → 1+e j ≤ L*(1+e i))
    (hj' : ∀ i j, chain (A:=A) Sec R' i j ≠ 0 → 1+e j ≤ L*(1+e i))
    (hd : ∀ i, i ≠ 0 → Decrease (chain (A:=A) Sec R) e L D i)
    (hd' : ∀ i, i ≠ 0 → Decrease (chain (A:=A) Sec R') e L D i) :
    AbsorbsBoth (A:=A) Sec R R' M := by
  have key {Q : Gate α d} (hj : ∀ i j, chain (A:=A) Sec Q i j ≠ 0 → 1+e j ≤ L*(1+e i))
      (hd : ∀ i, i ≠ 0 → Decrease (chain (A:=A) Sec Q) e L D i) (i : Fin (Sec.k+1)) (hi : i ≠ 0) :
      1 + ∑ j, LaxData.pjl Q.R (Sec.P i) (Sec.P j) * (log (1+e j)/D) ≤ log (1+e i)/D := by
    have h := (hd i hi).log hL hc (fun j => pjl_nonneg _ _ _)
      (pjl_row_one Sec Q.R Q.unit_right i) (hj i)
    simp only [← mul_div_assoc, ← Finset.sum_div]
    conv_lhs => lhs; rw [← div_self hD.ne']
    rw [← add_div, div_le_div_iff_of_pos_right hD]
    exact h
  exact ⟨hM,fun i => log (1+e i)/D, by simp [hz], fun i =>
    div_nonneg (Real.log_nonneg (by linarith [hc i])) hD.le,key hj hd,key hj' hd',
    fun i => (div_le_iff₀ hD).mpr (hb i)⟩

theorem absorbs (hD : 0 < D) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hz : e 0 = 0) (hc : ∀ i, 0 ≤ e i) (hb : ∀ i, log (1+e i) ≤ M*D)
    (hj : ∀ i j, chain (A:=A) Sec R i j ≠ 0 → 1+e j ≤ L*(1+e i))
    (hd : ∀ i, i ≠ 0 → Decrease (chain (A:=A) Sec R) e L D i) :
    Absorbs (A:=A) Sec R M :=
  (absorbs_both hD hM hL hz hc hb hj hj hd hd).left

end Casimir

end Kpz.ThermalRegister
