module

public import Quench.Potts.EntireEndpoint
public import Quench.Potts.StripCorrection

/-!
# Exponential growth of the entire rows in a fixed ring
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

def Vertical (f : ℂ → ℂ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ band, ‖f z‖ ≤ exp (B * (1 + |z.im|))

namespace Vertical

variable {f g : ℂ → ℂ}

theorem const (c : ℂ) : Vertical (fun _ => c) := by
  refine ⟨‖c‖, norm_nonneg _, fun z _ => le_trans ?_ (add_one_le_exp _)⟩
  nlinarith [norm_nonneg c, abs_nonneg z.im]

theorem mul (hf : Vertical f) (hg : Vertical g) : Vertical (fun z => f z * g z) := by
  obtain ⟨B,hB,b⟩ := hf
  obtain ⟨D,hD,d⟩ := hg
  refine ⟨B+D, by positivity, fun z hz => ?_⟩
  rw [add_mul, exp_add, norm_mul]
  gcongr
  · exact b z hz
  · exact d z hz

theorem div_const (hf : Vertical f) (c : ℂ) : Vertical (fun z => f z / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem add (hf : Vertical f) (hg : Vertical g) : Vertical (fun z => f z + g z) := by
  obtain ⟨B,hB,b⟩ := hf
  obtain ⟨D,hD,d⟩ := hg
  refine ⟨B+D+1, by positivity, fun z hz => ?_⟩
  have h : 0 ≤ 1 + |z.im| := by positivity
  have ht : 2 ≤ exp (1 + |z.im|) := by linarith [add_one_le_exp (1 + |z.im|), abs_nonneg z.im]
  rw [add_mul, one_mul, exp_add]
  refine le_trans (norm_add_le _ _) (le_trans ?_
    (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
  rw [mul_two]
  exact add_le_add ((b z hz).trans (exp_le_exp.mpr (by gcongr; linarith)))
    ((d z hz).trans (exp_le_exp.mpr (by gcongr; linarith)))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, Vertical (f i)) :
    Vertical fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a).add ih

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, Vertical (f i)) :
    Vertical fun z => ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hf a).mul ih

theorem sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ exp |z.im| := by
  refine le_trans (b := cosh z.im) ?_ ?_
  · apply (sq_le_sq₀ (norm_nonneg _) (cosh_pos _).le).mp
    rw [Inversion.sin_norm, cosh_sq]
    nlinarith [sin_sq_add_cos_sq z.re, sq_nonneg (cos z.re)]
  rw [Real.cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self z.im), exp_le_exp.mpr (neg_le_abs z.im)]

theorem amp (l : ℝ) (h : ∀ z ∈ band, f z ∈ band ∧ |(f z).im| = |z.im|) :
    Vertical (fun z => amplitude l (f z)) := by
  refine div_const (f := fun z => Inversion.wave l (f z)) ?_ _
  by_cases hl : l = 0
  · refine ⟨1, zero_le_one, fun z hz => ?_⟩
    simp only [Inversion.wave, ite_eq_left hl, one_mul]
    obtain ⟨⟨ha,hb⟩,he⟩ := h z hz
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg ha, he]
    linarith [add_one_le_exp (1 + |z.im|)]
  · refine ⟨|l|, abs_nonneg _, fun z hz => ?_⟩
    simp only [Inversion.wave, ite_eq_right hl]
    refine (sin_bound _).trans (exp_le_exp.mpr ?_)
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, abs_mul, (h z hz).2]
    gcongr
    linarith

theorem maximum (hf : Vertical f) (hd : DifferentiableOn ℂ f band)
    {M : ℝ} (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ M) (h₁ : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ band) : ‖f z‖ ≤ M := by
  refine PhragmenLindelof.vertical_strip ?_ ?_ h₀ h₁ hz.1 hz.2
  · refine (hd.mono (closure_minimal ?_ ?_)).diffContOnCl
    · exact fun _ hx => ⟨hx.1.le,hx.2.le⟩
    · exact isClosed_Icc.preimage Complex.continuous_re
  obtain ⟨B,hB,b⟩ := hf
  refine ⟨1, by linarith [Real.two_le_pi], B, Asymptotics.IsBigO.of_bound 1 ?_⟩
  rw [eventually_inf_principal]
  filter_upwards with w hw
  rw [one_mul, one_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (b _ ⟨hw.1.le,hw.2.le⟩).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) hB

end Vertical

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J}

theorem RowLine.entire_vertical (L : RowLine C s) (l : ℝ) : Vertical (L.entireValue l) := by
  have ha := Vertical.amp l (f := fun z => 1-z) (by
    intro z hz
    obtain ⟨ha,hb⟩ := hz
    simp [band]
    constructor <;> linarith)
  have hd := (Vertical.amp l (f := fun z => z) (fun z hz => ⟨hz,rfl⟩)).div_const
    (2 * (cos l : ℂ))
  change Vertical fun z => L.entireValue l z
  simp only [entireValue, value, Matrix.mulVec, dotProduct, entireRow, homogeneous, Matrix.of_apply]
  apply Vertical.div_const
  refine Vertical.sum _ _ (fun i => Vertical.mul ?_ (.const _))
  refine Vertical.prod _ _ fun j => ?_
  exact ((ha.mul (.const _)).add hd).mul (ha.add (((Vertical.const _).mul hd).mul (.const _)))

end Quench.Potts
end
