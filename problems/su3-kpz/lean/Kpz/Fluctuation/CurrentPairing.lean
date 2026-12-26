import Kpz.Fluctuation.TransferVariance

/-!
# Mixed colours and two times in the integrated current

For two finite intervals the mixed response splits into a scalar
function of space and time and the normalized trace of the two
charges. Taking the intervals to infinity separates the two ends.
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

variable {r : Mat (Fin d)}

lemma separated_ends {v w : Hs d} (hv : v ∈ H0) (hw : w ∈ H0) :
    Tendsto (fun L : ℕ => ⟪v-Sh (L:ℤ) v,w-Sh (L:ℤ) w⟫_ℂ)
      atTop (𝓝 (2*⟪v,w⟫_ℂ)) := by
  have hr := Nonlinear.mixed_difference hv hw
  have hi := Nonlinear.mixed_difference (H0.smul_mem Complex.I hv) hw
  simp only [map_smul,← smul_sub,inner_smul_left,Complex.conj_I,neg_mul,
    Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    neg_neg] at hi
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  simp only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_add_im] at h
  convert h using 2
  rw [mul_assoc,← mul_add,Complex.re_add_im]

lemma colour_trace (hr : rᴴ = r) (q : Mat (Fin d)) :
    ⟪qv r 0,qv q 0⟫_ℂ = ntr (r*q) := by
  unfold qv
  rw [inner_emb,conjTranspose_loc,hr,loc_mul_loc,trace_loc]
  simp [ntr]
  left
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

def endKernel (q : Mat (Fin d)) (s t : ℝ) (x : ℤ) :=
  ct q (t-s) x - ct q s x - (ct q t x - ct q 0 x)

lemma endKernel_symm (q : Mat (Fin d)) (s t : ℝ) (x : ℤ) :
    endKernel q s t x = endKernel q t s x := by
  unfold endKernel
  rw [← neg_sub t s,ct_neg]
  ring

lemma colour_pair (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (x y : ℤ) (s t : ℝ) :
    ⟪U s (qv r x) - qv r x,U t (qv q y) - qv q y⟫_ℂ =
      (endKernel q s t (x-y):ℂ) * ntr (r*q) := by
  have he := Nonlinear.mixed hd hh hq ht hr hr' x y 0
  rw [(swapBond d).U_zero] at he
  rw [inner_sub_left,inner_sub_right,inner_sub_right,(swapBond d).inner_U_left,
    (swapBond d).inner_U_left,← (swapBond d).U_add,add_comm (-s),← sub_eq_add_neg,
    Nonlinear.mixed hd hh hq ht hr hr',Nonlinear.mixed hd hh hq ht hr hr',
    Nonlinear.mixed hd hh hq ht hr hr',he,ct_neg,colour_trace hr,endKernel]
  push_cast
  ring

def endSum (q : Mat (Fin d)) (s t : ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ range L, ∑ j ∈ range L, endKernel q s t ((i:ℤ)+1-(j+1:ℤ))

theorem end_pairing (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (s t : ℝ) :
    Tendsto (fun L => (endSum q s t L:ℂ) * ntr (r*q))
      atTop (𝓝 (2*⟪Nt r s,Nt q t⟫_ℂ)) := by
  refine (separated_ends (Nt_mem_H0 (q:=r) s) (Nt_mem_H0 (q:=q) t)).congr fun L => ?_
  have h (a : Mat (Fin d)) (u : ℝ) := sum_U_qv (q:=a) u L
  simp only [ShL_apply] at h
  rw [← h,← h,sum_inner,endSum]
  simp only [inner_sum,colour_pair hd hh hq ht hr hr',Complex.ofReal_sum,sum_mul]

theorem current_polarization (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (s t : ℝ) :
    2*⟪Nt q s,Nt q t⟫_ℂ =
      ((‖Nt q s‖^2 + ‖Nt q t‖^2 - ‖Nt q (t-s)‖^2 : ℝ) : ℂ) := by
  have h₁ := end_pairing hd hh hq ht hh ht s t
  have h₂ := end_pairing hd hh hq ht hh ht t s
  have he : endSum q t s = endSum q s t := by
    funext L
    simp only [endSum,endKernel_symm q t s]
  rw [he] at h₂
  have hs := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (tendsto_nhds_unique h₁ h₂)
  rw [← current_distance q s t]
  push_cast
  have hb (v : Hs d) : (‖v‖:ℂ)^2 = ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  rw [hb,hb,hb,inner_sub_left,inner_sub_right,inner_sub_right,hs]
  ring

theorem current_pairing (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (s t : ℝ) :
    ⟪Nt r s,Nt q t⟫_ℂ = ntr (r*q) / (2*(chi q:ℂ)) *
      ((‖Nt q s‖^2 + ‖Nt q t‖^2 - ‖Nt q (t-s)‖^2 : ℝ) : ℂ) := by
  have h₁ := (end_pairing hd hh hq ht hr hr' s t).mul_const (ntr (q*q))
  have h₂ := (end_pairing hd hh hq ht hh ht s t).mul_const (ntr (r*q))
  have he := tendsto_nhds_unique (h₁.congr fun _ => mul_right_comm _ _ _) h₂
  rw [← colour_trace hh,inner_qv_qv_self hh,current_polarization hd hh hq ht] at he
  have hc := Complex.ofReal_ne_zero.mpr (chi_pos hh hq).ne'
  field_simp
  linear_combination he

end Kpz.Fluctuation
