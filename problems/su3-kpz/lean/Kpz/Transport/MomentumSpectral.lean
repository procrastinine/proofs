import Kpz.Transport.MomentumLayer
import Kpz.Main

/-! Constant-level spectral weight on intervals of frequency scales. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- A clipped lower bound forces the indicated normalized current mass at arbitrarily
small positive scales. This quantification includes possibly unbounded normalized mass. -/
theorem spectral_frequently_of_clipped {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ univ = 2)
    {c H : ℝ} (hH : 0 < H) (hc : ∀ h, 0 < h → h ≤ H → c/h^((1:ℝ)/3) ≤ clippedCurrent μ h)
    {a : ℝ} (ha : a < c/3) (v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∃ v, 0 < v ∧ v < v₀ ∧ a*v^((2:ℝ)/3) ≤ psi μ v := by
  by_cases hapos : 0 < a
  · let v := min (v₀/2) H
    have hv : 0 < v := lt_min (half_pos hv₀) hH
    let x := min (1/2) (min (v/2) ((c-3*a)*v/4))
    have hx : 0 < x := by dsimp [x]; apply lt_min (by norm_num); exact lt_min (half_pos hv) (by nlinarith [mul_pos (by linarith : 0 < c-3*a) hv])
    have hx1 : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hxv : x ≤ v/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hxs : x ≤ (c-3*a)*v/4 := (min_le_right _ _).trans (min_le_right _ _)
    have hxv' : x^3 ≤ v := by
      have h := pow_le_pow_left₀ hx.le hx1 2
      nlinarith [mul_le_mul_of_nonneg_right h hx.le]
    have hz : (x^3)^((1:ℝ)/3) = x := by rw [← Real.rpow_natCast_mul hx.le]; norm_num
    have hold := hc (x^3) (by positivity) (hxv'.trans (min_le_right _ _))
    by_contra! hno
    have hm := clipped_slice_le μ (by positivity : 0 < x^3) hxv' hapos.le
      (fun y hy => (hno y ((by positivity : 0 < x^3).trans hy.1)
        (hy.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hv₀)))).le)
    have hu := clipped_total_le μ hμ hv
    rw [hz, div_le_iff₀ hx] at hold
    rw [hz] at hm
    have hm' := mul_le_mul_of_nonneg_right hm hx.le
    have ht := mul_le_mul_of_nonneg_right hu hx.le
    have hq : (3*a/x + clippedCurrent μ v)*x = 3*a+clippedCurrent μ v*x := by field_simp
    rw [hq] at hm'
    have e : (2/v)*x ≤ (c-3*a)/2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hv (by norm_num)]; nlinarith
    linarith
  · refine ⟨v₀/2,half_pos hv₀,half_lt_self hv₀,?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hapos) (Real.rpow_nonneg (half_pos hv₀).le _)).trans
      ENNReal.toReal_nonneg

/-- The zero-momentum limsup bound in its arbitrarily-small-scale formulation. -/
theorem momentum_spectral_limsup (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {a : ℝ} (ha : a < csharp d/3) (v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∃ v, 0 < v ∧ v < v₀ ∧ a*v^((2:ℝ)/3) ≤ psi (Ik q 0) v :=
  spectral_frequently_of_clipped (Ik_univ hH h0 htr _) zero_lt_one
    (fun _ hh hh1 => momentum_clipped_lower hd hH h0 htr hh hh1 (by simp [Dk, hh.le])) ha v₀ hv₀

/-- The finite-interval supremum at positive dispersion. -/
theorem momentum_spectral_sup (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {k : ℝ} (hD : 0 < Dk k) (hD' : Dk k < 1/2) :
    csharp d/3-(2/3)*sqrt (2*Dk k) ≤
      sSup ((fun v => psi (Ik q k) v/v^((2:ℝ)/3)) '' Icc ((2*Dk k)^((3:ℝ)/2)) 1) := by
  let h := (2*Dk k)^((3:ℝ)/2)
  let x := sqrt (2*Dk k)
  let M := (fun v => psi (Ik q k) v/v^((2:ℝ)/3)) '' Icc h 1
  have hh : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hh1 : h ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have hx : 0 < x := sqrt_pos.mpr (by positivity)
  have he : h^((1:ℝ)/3) = x := by
    dsimp [h,x]; rw [← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  have hμ := Ik_univ hH h0 htr k
  have bdd : BddAbove M := by
    use 2/h^((2:ℝ)/3)
    rintro _ ⟨v,hv,rfl⟩
    have hvp := hh.trans_le hv.1
    have hm : psi (Ik q k) v ≤ 2 := by
      have hb := measureReal_mono (μ:=Ik q k) (subset_univ (Icc (-v) v))
      simpa [psi,measureReal_def,hμ] using hb
    exact (div_le_div_of_nonneg_right hm (Real.rpow_nonneg hvp.le _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hh _)
        (Real.rpow_le_rpow hh.le hv.1 (by norm_num)))
  have hs (v : ℝ) (hv : v ∈ Icc h 1) : psi (Ik q k) v ≤ sSup M*v^((2:ℝ)/3) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (hh.trans_le hv.1) _)).mp (le_csSup bdd ⟨v,hv,rfl⟩)
  have hM : 0 ≤ sSup M := by
    apply le_trans (div_nonneg (show 0 ≤ psi (Ik q k) h from ENNReal.toReal_nonneg)
      (Real.rpow_nonneg hh.le ((2:ℝ)/3)))
    exact le_csSup bdd ⟨h,⟨le_rfl,hh1⟩,rfl⟩
  have hlow := momentum_clipped_lower hd hH h0 htr hh hh1 le_rfl
  have hup := clipped_slice_le (Ik q k) hh hh1 hM (fun v hv => hs v ⟨hv.1.le,hv.2⟩)
  have htail := clipped_total_le _ hμ zero_lt_one
  rw [he, div_le_iff₀ hx] at hlow
  rw [he] at hup
  have hu := mul_le_mul_of_nonneg_right hup hx.le
  have ht := mul_le_mul_of_nonneg_right htail hx.le
  rw [add_mul, div_mul_cancel₀ _ hx.ne'] at hu
  change csharp d/3 - 2/3*x ≤ sSup M
  linarith

end Kpz.Transport
