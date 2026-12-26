import Kpz.Fluctuation.CurrentSum

/-!
# Uniform continuity at the physical time scale

The large-time transfer variance fixes the growth exponent. On
a bounded time interval the integrated current is bounded by the
interval length times the norm of the local current. Together these
estimates allow the rescaled time to vary with the system size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

def transfer (q : Mat (Fin d)) (t : ℝ) (N : ℕ) :=
  (N:ℂ)⁻¹ • Nt q ((N:ℝ)^3*t)

lemma transfer_sq (q : Mat (Fin d)) (t : ℝ) (N : ℕ) :
    ‖transfer q t N‖^2 = ‖Nt q ((N:ℝ)^3*t)‖^2 / (N:ℝ)^2 := by
  rw [transfer,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow,div_eq_inv_mul]

lemma transfer_cocycle (q : Mat (Fin d)) (s t : ℝ) (N : ℕ) :
    transfer q (s+t) N = transfer q s N + physical d s N (transfer q t N) := by
  simp only [transfer,physical,mul_add,current_cocycle,smul_add,map_smul]

lemma transfer_distance (q : Mat (Fin d)) (s t : ℝ) (N : ℕ) :
    ‖transfer q t N - transfer q s N‖ = ‖transfer q (t-s) N‖ := by
  simp only [transfer,← smul_sub,norm_smul,current_distance,mul_sub]

lemma transfer_asymptotic {G : ℝ → ℝ} (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) :
    Tendsto (fun t : ℝ => ‖Nt q t‖^2 / t^(2/3:ℝ)) atTop
      (𝓝 (chi q * momentCoefficient G 1)) := by
  refine ((h.bondVariance_tendsto hd hh hq ht).const_mul (chi q)).congr'
    (.of_forall fun t => ?_)
  dsimp only; rw [norm_Nt_sq hh hq ht,bondVariance,mul_div_assoc]

lemma transfer_growth (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖Nt q t‖^2 ≤ C * (1 + |t|^(2/3:ℝ)) := by
  obtain ⟨G,hG,_⟩ := exchange_limit hd hh hq ht
  let A := chi q * momentCoefficient G 1 + 1
  have hA : 0 < A := by
    have hc := chi_pos hh hq
    have hm := hG.momentCoefficient_pos hd hh hq ht (by norm_num : (0:ℝ) < 1) (by norm_num)
    unfold A; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((transfer_asymptotic hG hd hh hq ht).eventually
      (gt_mem_nhds (show chi q * momentCoefficient G 1 < A by unfold A; linarith)))
  refine ⟨A+(T*‖jv q 0‖)^2,by positivity,fun t => ?_⟩
  rw [← current_abs q t]
  have hp : 0 ≤ |t|^(2/3:ℝ) := by positivity
  by_cases he : t = 0
  · subst t; simp only [abs_zero,current_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]; positivity
  rcases le_total T |t| with hs|hs
  · have hu := (div_lt_iff₀ (by positivity : 0 < |t|^(2/3:ℝ))).mp (hT _ hs)
    exact hu.le.trans (mul_le_mul (by nlinarith) (by linarith) hp (by positivity))
  · have hu : ‖Nt q |t|‖ ≤ |t| * ‖jv q 0‖ :=
      Kpz.ThermalTransport.timeSum.norm_le globalUnitaryGroup (abs_nonneg t) _
    have hv := pow_le_pow_left₀ (norm_nonneg _) (hu.trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) 2
    exact hv.trans ((le_add_of_nonneg_left hA.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))

lemma cubic_scale (N : ℕ) (t : ℝ) (k : ℕ) :
    |(N:ℝ)^3*t|^((k:ℝ)/3) = (N:ℝ)^k * |t|^((k:ℝ)/3) := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3),
    Real.mul_rpow (by positivity) (abs_nonneg _),← Real.rpow_natCast_mul (by positivity)]
  rw [show ((3:ℕ):ℝ)*((k:ℝ)/3)=k by push_cast;ring,Real.rpow_natCast]

lemma transfer_small (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun N => ‖transfer q (s N) N‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := transfer_growth hd hh hq ht
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2
  have h₂ := hs.abs.rpow_const (p:= (2/3:ℝ)) (Or.inr (by norm_num))
  have hu := (h₁.add h₂).const_mul C
  simp only [Pi.inv_apply,abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),
    zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at hu
  have he : Tendsto (fun N => ‖transfer q (s N) N‖^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [transfer_sq]
    refine (div_le_div_of_nonneg_right (h _) (sq_nonneg _)).trans_eq ?_
    have hc := cubic_scale N (s N) 2
    simp only [Nat.cast_ofNat] at hc
    rw [hc]
    field_simp
  simpa using he.sqrt

end Kpz.Fluctuation
