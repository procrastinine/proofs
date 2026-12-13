import Kpz.Profile.WaveSutherland
import Kpz.LaxFamily.Exists
import Kpz.Fibre.SwapDynamics

/-!
# Charge and current overlaps of rectangular rows

Using an auxiliary representation whose height can grow with the
number of colours gives a lower bound uniform in the site dimension.
For every height both overlaps are sums of the same geometric series.
The current series starts one site later.
-/

noncomputable section
open Filter Topology Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.LaxFamily Scatter Scatter.RectangleModule Cut

variable {d a s : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Ratio of the charge variance on the rectangle to that at one site. -/
def rowVariance (d a s : ℕ) : ℝ := traceFactor d a s * d

/-- Squared normalizing factor of the rational row. -/
def rowDenom (a s : ℕ) (u : ℝ) : ℝ := u^2 + halfWidth a s^2

/-- Leading coefficient of the auxiliary variance as the width grows. -/
def varianceRatio (d a : ℕ) : ℝ := a * ((d:ℝ)-a) / ((d:ℝ)^2-1)

lemma rowVariance_factor (d a s : ℕ) [NeZero d] :
    rowVariance d a s = varianceRatio d a * s * ((d:ℝ)+s) := by
  unfold rowVariance varianceRatio traceFactor
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mul_comm (d:ℝ),←div_div,div_mul_cancel₀ _ hd]
  ring

omit [NeZero d] in
lemma varianceRatio_one (hd : 2 ≤ d) : varianceRatio d 1 = 1 / ((d:ℝ)+1) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h : (d:ℝ)^2-1 ≠ 0 := by nlinarith
  unfold varianceRatio
  push_cast
  field_simp
  ring

lemma rowVariance_one (hd : 2 ≤ d) (s : ℕ) : rowVariance d 1 s = gam d s := by
  rw [rowVariance_factor,varianceRatio_one hd,gam]
  ring

lemma rowDenom_one (s : ℕ) (u : ℝ) : rowDenom 1 s u = Wu s u := by
  unfold rowDenom halfWidth Wu
  push_cast
  ring

lemma rowDenom_ge (ha : 1 ≤ a) (hs : 1 ≤ s) (u : ℝ) : 1 ≤ rowDenom a s u := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hw : 1 ≤ halfWidth a s := by unfold halfWidth; linarith
  exact (one_le_pow₀ hw).trans (le_add_of_nonneg_left (sq_nonneg u))

private lemma shifted_geometric {lam z : ℂ} (hz : z ≠ 0) (hl : ‖lam * z‖ < 1)
    (g c : ℂ) :
    HasSum (fun m : ℤ => z^m * (c * (ovG lam g (m-1) - ovG lam g m)))
      (c*g*z*(z-1)/(1-lam*z)) := by
  have h := ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr
    ((hasSum_window_series (c*g) hl).sub (hasSum_window_series 0 hl))).mul_left z
  have he (j : ℤ) : ovG lam g j = ovQ lam (j-1)*g := by
    simp only [ovG,ovQ]
    split_ifs <;> first | rfl | exact (zero_mul _).symm | omega
  convert h using 1
  · funext m
    simp only [Function.comp_apply,Equiv.subRight_apply,he]
    rw [←mul_sub (z^(m-1)),←mul_assoc z (z^(m-1)),show z*z^(m-1) = z^m by
      calc
        _ = z^((m-1)+1) := by rw [zpow_add₀ hz,zpow_one,mul_comm]
        _ = _ := by simp]
    ring
  · ring

private lemma decay_norm {W : ℝ} (hw : 1 ≤ W) :
    ‖((1-1/W:ℝ):ℂ)‖ < 1 := by
  have hp := zero_lt_one.trans_le hw
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hw hp.le))]
  exact sub_lt_self _ (by positivity)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
  {S : Kpz.LaxFamily.Setting n d}

theorem rectangle_overlaps (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (u k : ℝ) :
    let T := (R.realGate S hS ha ha₁ u).Tf k
    let z := Complex.exp (-(k:ℂ)*Complex.I)
    let W := rowDenom a s u
    let γ := rowVariance d a s
    let l := 1-1/W
    ⟪ek q k,T (ek q k)⟫_ℂ = 1 + ((γ/W:ℝ):ℂ)*((z-1)/(1-(l:ℂ)*z)) ∧
    ⟪xk q k,T (ek q k)⟫_ℂ = ((2*u*γ/W^2:ℝ):ℂ)*z*(z-1)/(1-(l:ℂ)*z) := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hH ht
  intro T z W γ l
  let F := fixedData R hS ha
  have hF : F.R1 := fixedData_real R hS ha ha₁
  have hF' : F.R2 := fixedData_sutherland R hS hP ha
  let G := laxGate F hF 1 le_rfl u
  have hκ : F.κ = 1 := fixedData_kappa R hS ha
  have hγ : F.γ 1 = γ := fixedData_gamma R hS ha
  have hw : u^2+F.W 1 = W := rfl
  have hlam : laxLam F 1 u = l := by rw [laxLam,hκ,hw]
  have hl : ‖((laxLam F 1 u:ℝ):ℂ)‖ < 1 := by rw [hlam]; exact decay_norm (rowDenom_ge ha₁ hs u)
  have hc := chargeGate_lax F hF le_rfl u y
  have hχ : ((chi (S.V.act y):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chi_pos hH h0).ne'
  constructor
  · have h := G.inner_ek_Tf_ek hc hH h0 ht hl k
    rw [lax_A1 F hF le_rfl u y,hκ,hγ,hw,hlam,one_mul,Complex.ofReal_mul,←mul_assoc,
      inv_mul_cancel₀ hχ,one_mul,mul_div_assoc] at h
    exact h
  · have h := G.hasSum_overlap_fib (swapBond d) hc (swap_conserves _) hH h0 ht (Or.inr hl) k
    have hj : (swapBond d).jcur2 (S.V.act y) = (bondOf S).jcur2 (S.V.act y) := by
      have he : (bondOf S).h = (swapBond d).h := by
        change toCfg S.h = _
        rw [hP,toCfg_swapM,swapBond_h]
      rw [Bond.jcur2,Bond.jcur2,he]
    rw [xk_swap,hj,lax_g F hF hF' le_rfl u y,hκ,hγ,hw,mul_one] at h
    have hz : ‖z‖ = 1 := by
      unfold z
      rw [show -(k:ℂ)*Complex.I = ((-k:ℝ):ℂ)*Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have he : ‖((laxLam F 1 u:ℝ):ℂ)*z‖ < 1 := by rw [norm_mul,hz,mul_one]; exact hl
    refine (h.unique (shifted_geometric hz' he _ _)).trans ?_
    rw [hlam,Complex.ofReal_mul,←mul_assoc,inv_mul_cancel₀ hχ,one_mul]

end Kpz.Profile.Optical
