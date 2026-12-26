import Kpz.Fluctuation.SpatialSum
import Kpz.ThermalCorrected.ProbeShift
import Kpz.Transport.BondSpectralMeasure

/-!
# The variance of a spatially averaged current

The uniform momentum bound gives a variance proportional to the
number of cuts in the spatial sum. The continuity equation relates
the difference of the currents at two cuts to the change of the
charge between them.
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

lemma current_smul (c : ℂ) (q : Mat (Fin d)) (t : ℝ) : Nt (c • q) t = c • Nt q t := by
  have he : jv (c • q) 0 = c • jv q 0 := by
    rw [jv,jv,jcur,jcur,loc_smul,loc_smul,← smul_sub,Matrix.smul_mul,
      smul_comm Complex.I,emb_smul]
  simp only [Nt,he,map_smul,intervalIntegral.integral_smul]

lemma current_add (q r : Mat (Fin d)) (t : ℝ) : Nt (q+r) t = Nt q t + Nt r t := by
  have he : jv (q+r) 0 = jv q 0 + jv r 0 := by
    simp only [jv,jcur,loc_add,add_sub_add_comm,add_mul,smul_add,emb_add]
  have hi (v : Hs d) : IntervalIntegrable (fun u => U u v) MeasureTheory.volume 0 t :=
    ((swapBond d).continuous_U v).intervalIntegrable _ _
  simp only [Nt,he,map_add,intervalIntegral.integral_add (hi _) (hi _)]

lemma current_zero (q : Mat (Fin d)) : Nt q 0 = 0 := by simp [Nt]

lemma current_cocycle (q : Mat (Fin d)) (s t : ℝ) :
    Nt q (s+t) = Nt q s + U s (Nt q t) := by
  have he : U s (Nt q t) = Nt q (s+t) - Nt q s :=
    Kpz.ThermalTransport.timeSum.translate globalUnitaryGroup t s (jv q 0)
  rw [he,add_sub_cancel]

lemma current_distance (q : Mat (Fin d)) (s t : ℝ) :
    ‖Nt q t - Nt q s‖ = ‖Nt q (t-s)‖ := by
  have h := current_cocycle q s (t-s)
  rw [add_sub_cancel] at h
  rw [h,add_sub_cancel_left,(swapBond d).norm_U]

lemma current_abs (q : Mat (Fin d)) (t : ℝ) : ‖Nt q |t|‖ = ‖Nt q t‖ := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  have h := current_distance q t 0
  rw [current_zero,zero_sub,zero_sub,norm_neg] at h
  rw [abs_of_nonpos ht,h]

lemma spatial_smul (c : ℂ) (m : ℕ) (x : Hs d) :
    spatialSum m (c • x) = c • spatialSum m x := by
  simp only [spatialSum,map_smul,Finset.smul_sum]

lemma normalized_chi (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) :
    chi (normalizedProbe q) = 1 := by
  obtain ⟨he,h₁,_⟩ := normalize_probe hh ht
  have h := inner_qv_qv_self h₁.eq 0
  rw [← he,inner_self_eq_norm_sq_to_K,norm_ev hh hq] at h
  apply Complex.ofReal_injective
  simpa using h.symm

theorem current_sum_bound (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : ℝ),
      ‖spatialSum m (Nt q t)‖^2 ≤ C * |t|^(4/3:ℝ) * m := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := exists_physical hS hP (show q.IsHermitian from hh) hq ht
  obtain ⟨C,hC,hb⟩ := current_upper hd hh hq ht
  have hc := chi_pos hh hq
  refine ⟨chi q * C,by positivity,fun m t => ?_⟩
  have hu := (current_density hJ hd hh hq ht t).mono fun k hk => hk.trans_le (hb k t)
  have ha := spatial_bound (current_mem hJ t) hu J.hermitian.eq J.traceless m
  rw [normalized_chi hh hq ht,mul_one] at ha
  let c := (Real.sqrt (chi q):ℂ)
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have he : Nt q t = c • Nt (normalizedProbe q) t := by
    rw [normalizedProbe,current_smul,smul_inv_smul₀ hn]
  rw [he,spatial_smul,norm_smul,mul_pow,show ‖c‖^2 = chi q from by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le]]
  exact (mul_le_mul_of_nonneg_left ha hc.le).trans_eq (by ring)

lemma block_difference (q : Mat (Fin d)) (m : ℕ) (t : ℝ) :
    qL q (1-(m:ℤ)) m - U t (qL q (1-(m:ℤ)) m) =
      Nt q t - Sh (-(m:ℤ)) (Nt q t) := by
  rw [← spatial_spin,spatialSum,map_sum,← sum_sub_distrib]
  have he (i : ℕ) :
      Sh (-(i:ℤ)) (qv q 0) - U t (Sh (-(i:ℤ)) (qv q 0)) =
      Sh (-(i:ℤ)) (Nt q t) - Sh (-((i+1:ℕ):ℤ)) (Nt q t) := by
    rw [(swapBond d).U_Sh,← map_sub,current_gradient,map_sub,Sh_add]
    rw [show -(i:ℤ) + -1 = -((i+1:ℕ):ℤ) by omega]
  simp_rw [he]
  rw [sum_range_sub' (fun i => Sh (-(i:ℤ)) (Nt q t)),Nat.cast_zero,neg_zero,Sh_zero]

end Kpz.Fluctuation
