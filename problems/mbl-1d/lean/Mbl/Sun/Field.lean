module

public import Mbl.Sun.Transfer
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A field with bounded density

The field coefficient need only be a Hermitian involution. The old vector
belongs to one eigenspace, and its residual is in the opposite eigenspace.
Thus the bound applies to arbitrary couplings between the two blocks,
including rectangular couplings.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory Filter
open scoped Interval Matrix.Norms.L2Operator ComplexOrder

/-- Domination by ρ times Lebesgue measure. -/
def BoundedDensity (μ : Measure ℝ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ μ ≤ ENNReal.ofReal ρ • volume

variable {μ : Measure ℝ} {ρ : ℝ}

theorem BoundedDensity.integral_bound (hμ : BoundedDensity μ ρ) {f : ℝ → ℝ} {c : ℝ}
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ a b : ℝ, a ≤ b → (∫ x in a..b, f x) ≤ c) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ρ * c := by
  have he : ∀ᶠ t : ℝ in atTop, (∫ x in -t..t, f x) ≤ c := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h _ _ (by linarith)
  have hi : Integrable f volume := by
    refine integrable_of_intervalIntegral_norm_bounded c
      (fun i => hc.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (hp _)] using he
  have hb : (∫ x, f x) ≤ c :=
    le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) he
  have hi' := hi.smul_measure (ENNReal.ofReal_ne_top (r := ρ))
  refine ⟨hi'.mono_measure hμ.2, ?_⟩
  refine (integral_mono_measure hμ.2 (Eventually.of_forall hp) hi').trans ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hμ.1, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb hμ.1


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H S U : Matrix ι ι ℂ} {d w σ : ℝ} {u v : ι → ℂ}

private lemma real_sa (x : ℝ) : IsSelfAdjoint (x : ℂ) := by
  simp [IsSelfAdjoint]

theorem slope_positive (hS : S.IsHermitian) (hSS : S * S = 1)
    (hσ : σ = 1 ∨ σ = -1) : (1 - (σ : ℂ) • S).PosSemidef := by
  let B := 1 - (σ : ℂ) • S
  have hb : B.IsHermitian := isHermitian_one.sub (hS.smul (real_sa σ))
  have ht : (σ : ℂ) * σ = 1 := by rcases hσ with h|h <;> simp [h]
  have he : Bᴴ * B = (2 : ℂ) • B := by
    rw [hb.eq]
    unfold B
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul, ht, one_smul, two_smul]
    abel
  have h := (posSemidef_conjTranspose_mul_self B).smul (by simp : 0 ≤ (2 : ℂ)⁻¹)
  rw [he, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
  exact h

private lemma shift_spectral (hU : U ∈ unitary (Matrix ι ι ℂ))
    {E : ι → ℝ} (h : coords U H = realDiag E) (x : ℝ) :
    coords U (H - (x : ℂ) • 1) = realDiag (fun j => E j - x) := by
  rw [coords_sub, h]
  have hs : coords U ((x : ℂ) • 1) = (x : ℂ) • 1 := by
    unfold coords
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, (Unitary.mem_iff.mp hU).1]
  rw [hs]
  ext i j
  by_cases hij : i = j <;> simp [realDiag, hij]


/-- The smoothed spectral displacement of u from d + σh. -/
def transfer (w d σ : ℝ) (u : ι → ℂ) (U : ℝ → Matrix ι ι ℂ)
    (E : ℝ → ι → ℝ) (h : ℝ) : ℝ :=
  ∑ j, cost w (E h j - (d + σ * h)) * normSq ((star (U h) *ᵥ u) j)

variable {V : ℝ → Matrix ι ι ℂ} {E : ℝ → ι → ℝ}

/-- Field average for a spin coupled to an arbitrary finite system.
The operators and reference vector may be fixed after conditioning on
all previous choices. No regularity of the chosen diagonalizations
as functions of the new field is required. -/
theorem field_average (hμ : BoundedDensity μ ρ) (hw : 0 < w)
    (hH : H.IsHermitian) (hS : S.IsHermitian) (hSS : S * S = 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hu : S *ᵥ u = (σ : ℂ) • u)
    (hd : H *ᵥ u = (d : ℂ) • u + v)
    (hv : S *ᵥ v = -(σ : ℂ) • v)
    (hV : ∀ h, V h ∈ unitary (Matrix ι ι ℂ))
    (hE : ∀ h : ℝ, coords (V h) (H + (h : ℂ) • S) = realDiag (E h)) :
    Continuous (transfer w d σ u V E) ∧ Integrable (transfer w d σ u V E) μ ∧
      (∫ h, transfer w d σ u V E h ∂μ) ≤
        Real.pi * ρ / (2 * w) * (star v ⬝ᵥ v).re := by
  let A := H - (d : ℂ) • (1 : Matrix ι ι ℂ)
  let B := 1 - (σ : ℂ) • S
  have hA : A.IsHermitian := hH.sub (isHermitian_one.smul (real_sa _))
  have hB : B.PosSemidef := slope_positive hS hSS hσ
  have ht : (σ : ℂ) * σ = 1 := by rcases hσ with h|h <;> simp [h]
  have bu : B *ᵥ u = 0 := by
    unfold B
    rw [sub_mulVec, one_mulVec, smul_mulVec, hu,
      smul_smul, ht, one_smul, sub_self]
  have au : A *ᵥ u = v := by
    unfold A
    rw [sub_mulVec, hd, smul_mulVec, one_mulVec, add_sub_cancel_left]
  have bv : B *ᵥ A *ᵥ u = ((2 : ℝ) : ℂ) • (A *ᵥ u) := by
    unfold B
    rw [au, sub_mulVec, one_mulVec, smul_mulVec, hv, neg_smul, smul_neg,
      smul_smul, ht, one_smul, sub_neg_eq_add, ofReal_ofNat, two_smul]
  have he : transfer w d σ u V E = fun h => loss A B w u (σ * h) := by
    funext h
    symm
    apply loss_spectral hA hB hw bu (σ * h) (hV h)
    have hid : A - ((σ * h : ℝ) : ℂ) • B =
        H + (h : ℂ) • S - ((d + σ * h : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      unfold A B
      rw [ofReal_add, ofReal_mul, add_smul, smul_sub, smul_smul,
        mul_comm (σ : ℂ), mul_assoc, ht, mul_one]
      abel
    rw [hid]
    exact shift_spectral (hV h) (hE h) _
  rw [he]
  have hc := (loss_continuous hA hB hw u).comp (continuous_const.mul continuous_id'
    : Continuous (fun h : ℝ => σ * h))
  refine ⟨hc, ?_⟩
  have ha : ∀ a b : ℝ, a ≤ b →
      (∫ h in a..b, loss A B w u (σ * h)) ≤
        Real.pi / (2 * w) * (star v ⬝ᵥ v).re := by
    intro a b hab
    have hh := fun {a b : ℝ} (h : a ≤ b) =>
      loss_average hA hB hw (by norm_num : 0 < (2 : ℝ)) bv h
    rcases hσ with h|h
    · simpa only [h, one_mul, au] using hh hab
    · simp only [h, neg_one_mul, intervalIntegral.integral_comp_neg]
      simpa only [au] using hh (neg_le_neg hab)
  have hres := hμ.integral_bound hc (fun _ => loss_nonneg hA hB hw _ _) ha
  refine ⟨hres.1, hres.2.trans (le_of_eq ?_)⟩
  ring

end Mbl.Sun
