import Kpz.YangianBoundary.CellMoment
import Kpz.ThermalHierarchy.Secant

/-!
# The secant formula at every inverse temperature

The finite Kubo overlap is a divided difference of the crossing
moment. At zero inverse temperature we can take the derivative first,
because the exponential comparison survives a small difference quotient.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

private lemma near {f g : ℕ → ℝ} {x : ℝ} (hg : Tendsto g atTop (𝓝 x))
    (h : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 x) := by
  simp only [dist_eq_norm] at h
  simpa only [sub_add_cancel,zero_add] using (tendsto_zero_iff_norm_tendsto_zero.mpr h).add hg

omit [NeZero m] in
private lemma zero_width : width (0:Flows) ≤ m := by
  rw [width_le]
  simp

theorem cellMoment_limit :
    Tendsto (fun n => fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n β) atTop
      (𝓝 (Q.moment v (β • c))) := by
  have he : width (β • c) ≤ m := by
    simpa only [zero_add] using width_line zero_width (Nat.le_of_succ_le hc) β
  have hx : Tendsto (fun n => Q.momentCurve v m 0 c (momentIndex n) β) atTop
      (𝓝 (Q.moment v (β • c))) := by
    simpa only [momentCurve,zero_add,Function.comp_def] using
      (Q.moment_limit v he).comp momentIndex_top
  obtain ⟨C,ρ,_,hp,hr,h⟩ := Q.cellMoment_compare hc v (abs_nonneg β)
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hp.le hr).const_mul C).comp
    momentIndex_top
  rw [mul_zero] at ht
  refine near hx (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [h] with n hn
  rw [Real.dist_eq]
  exact hn β le_rfl

private lemma derivative_error {a b A B x y δ C D E k : ℝ} (hd : 0 < δ)
    (ha : |a - A| ≤ C * (k^2 * δ^2)) (hb : |b - B| ≤ C * (k^2 * δ^2))
    (hx : |a - b - δ*x| ≤ D * k^4 * δ^2) (hy : |A - B - δ*y| ≤ E * k^4 * δ^2) :
    |x-y| ≤ 2*C*(k^2*δ) + (D+E)*(k^4*δ) := by
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd]
  rw [abs_le] at ha hb hx hy ⊢
  constructor <;> linarith

theorem cellMoment_derivative_limit :
    Tendsto (fun n => deriv (fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n) 0) atTop
      (𝓝 (direction (Q.moment v) 0 c)) := by
  obtain ⟨C,ρ,_,hp,hr,h⟩ := Q.cellMoment_compare hc v zero_le_one
  let σ := Real.sqrt ρ
  have hσ : 0 < σ := Real.sqrt_pos.mpr hp
  have hσ' : σ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr)
  let D := 6 * (64*‖(Q.cellEnergy hc).h‖)^2 * (‖cellSpin (V.act v) m‖*64)^2
  let E := 6 * (32 * ‖(Q.localTerm (Nat.le_of_succ_le hc)).bond‖)^2 * (‖V.act v‖ * m * 32)^2
  have ht := (((tendsto_pow_const_mul_const_pow_of_lt_one 2 hσ.le hσ').const_mul (2*C)).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hσ.le hσ').const_mul (D+E))).comp momentIndex_top
  rw [mul_zero,mul_zero,zero_add] at ht
  have hx := (Q.moment_derivative_limit v zero_width (Nat.le_of_succ_le hc)).comp momentIndex_top
  refine near hx (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [h,momentIndex_top.eventually (eventually_gt_atTop 0)] with n hn hn'
  let _ : NeZero (momentIndex n) := ⟨hn'.ne'⟩
  have hd := pow_pos hσ (momentIndex n)
  have ht' : ρ^(momentIndex n) = (σ^(momentIndex n))^2 := by
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hp.le]
  rw [ht'] at hn
  rw [Real.dist_eq]
  have hs : |0 + σ^(momentIndex n)| ≤ 1 := by
    rw [zero_add,abs_of_pos hd]
    exact pow_le_one₀ hσ.le hσ'.le
  exact derivative_error hd (hn _ hs) (hn 0 (by norm_num))
    (fullMoment_remainder _ _ (momentIndex_bounds n).2 hd)
    (Q.momentCurve_remainder v zero_width (Nat.le_of_succ_le hc) 0 hd)

def cellStrip (n : ℕ) :=
  let H := chainH (Q.cellEnergy hc) n
  stripMoment H β (spinDeriv H (cellOrder (V:=V) v m n))
    (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n)

theorem cell_trace (n : ℕ) :
    Q.openOrdered hc v 0 n =
      ((-G.Cadj * deriv (fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n) 0 : ℝ) : ℂ) := by
  let H := chainH (Q.cellEnergy hc) n
  let X := chainQ (cellSpin (V.act v) m) n
  let Y := cellOrder (V:=V) v m n
  let F := fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n
  have e : (fun t => gibbs H t (spinDeriv X Y)) = fun t => -(G.Cadj:ℂ) * (F t:ℂ) := by
    funext t
    rw [Q.cell_crossing hc v t n,fullMoment_real _ _ (cellSpin_star (V.act_herm v))]
  have hd : HasDerivAt (fun t => gibbs H t (spinDeriv X Y)) (ThermalState.response H X Y 0) 0 :=
    hasDerivAt_gibbs _ _ _ (chain_Hermitian ..)
  have hf : HasDerivAt F (deriv F 0) 0 := (fullMoment_deriv _ _ _ _).differentiableAt.hasDerivAt
  rw [e] at hd
  rw [openOrdered,orderedProduct,← Q.cell_current_eq,← ThermalState.overlap,
    ThermalState.overlap_zero,Complex.ofReal_mul,Complex.ofReal_neg]
  exact hd.unique (hf.ofReal_comp.const_mul _)

theorem cell_secant (hb : β ≠ 0) (n : ℕ) :
    Q.openOrdered hc v β n + Complex.I * β * Q.cellStrip hc v β n =
      ((-G.Cadj * fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n β / β : ℝ) : ℂ) := by
  have h := kubo_current (chainH (Q.cellEnergy hc) n) (chainQ (cellSpin (V.act v) m) n)
    (cellOrder (V:=V) v m n) β
  rw [Q.cell_crossing hc v β n,Q.cell_current_eq,kubo_to_gibbs] at h
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,
    fullMoment_real _ _ (cellSpin_star (V.act_herm v)),eq_div_iff (Complex.ofReal_ne_zero.mpr hb),
    mul_comm]
  exact h

theorem cell_secant_limit :
    Tendsto (fun n => Q.openOrdered hc v β n + Complex.I * β * Q.cellStrip hc v β n) atTop
      (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) := by
  by_cases hb : β = 0
  · subst β
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,add_zero,Q.cell_trace,
      ThermalHierarchy.overlap_zero]
    have h := (Q.cellMoment_derivative_limit hc v).const_mul (-G.Cadj)
    simp only [direction,zero_add] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h
  simp only [Q.cell_secant hc v β hb,ThermalHierarchy.overlap,dslope_of_ne _ hb,
    slope_def_field,zero_smul,Q.moment_zero,sub_zero,mul_div_assoc]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (((Q.cellMoment_limit hc v β).div_const β).const_mul (-G.Cadj))

end Kpz.Yangian.RationalSquare
