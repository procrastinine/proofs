import Kpz.Transport.MomentumDual
import Kpz.Transport.MomentumRow

/-! The two-parameter rapidity inequality for the infinite permutation chain. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate BoundedContinuousFunction ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The bounded kernel arising by rationalizing the square root in the dual bound. -/
def xi (b ω : ℝ) := b^2/(1+sqrt (1+b^2*ω^2))

lemma xi_nonneg (b ω : ℝ) : 0 ≤ xi b ω := by dsimp [xi]; positivity

lemma xi_le (b ω : ℝ) : xi b ω ≤ b^2 := by
  unfold xi; rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg b) (sqrt_nonneg (1+b^2*ω^2))]

private def xiB (b : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (xi b)
    ((continuous_const).div (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))) (fun ω => show 1+sqrt (1+b^2*ω^2) ≠ 0 from ne_of_gt (by positivity)))
    (b^2) (fun ω => by rw [Real.norm_of_nonneg (xi_nonneg b ω)]; exact xi_le b ω)

private lemma ward_sqrt (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k b : ℝ) :
    ∫ ω, sqrt (1+b^2*ω^2) ∂Sk q k = 1+Dk k^2 * ∫ ω, xi b ω ∂Ik q k := by
  letI := (swapBond d).Sk_prob hH h0 htr k
  have hw := Sk_ward hH h0 htr k
  have hs := integrable_sq_of_ward (Ik_univ hH h0 htr k) hw
  have hi : Integrable (fun ω => ω^2*xi b ω) (Sk q k) :=
    (hs.mul_const (b^2)).mono' (by unfold xi; fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (xi_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (xi_le _ _) (sq_nonneg _))
  have e (ω : ℝ) : sqrt (1+b^2*ω^2) = 1+ω^2*xi b ω := by
    unfold xi
    have h := Real.sq_sqrt (show 0 ≤ 1+b^2*ω^2 by positivity)
    field_simp; linarith
  simp_rw [e]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  congr 1
  have he : ∫ ω, xi b ω ∂((Sk q k).withDensity (fun ω => ENNReal.ofReal (ω^2))) =
      ∫ ω, ω^2*xi b ω ∂(Sk q k) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae (ae_of_all _ fun ω => ?_)
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [hw, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at he
  exact he.symm

private lemma re_z_div (k l : ℝ) :
    (Complex.exp (-(k:ℂ)*Complex.I)/(1-(l:ℂ)*Complex.exp (-(k:ℂ)*Complex.I))).re =
      (cos k-l)/‖1-(l:ℂ)*Complex.exp (-(k:ℂ)*Complex.I)‖^2 := by
  rw [Complex.div_re,Complex.sq_norm,z_eq]
  simp
  rw [← add_div]
  congr 1
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re]
  linear_combination -l * Real.sin_sq_add_cos_sq k

private lemma dual_overlap (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u k : ℝ) :
    (ck k * ⟪(symGate s u).Tf k (ek q k),xk q k⟫_ℂ).re =
      (2*u*gam d s/Wu s u^2)*Dk k^2*(cos k-(1-1/Wu s u)) /
      ‖1-((1-1/Wu s u:ℝ):ℂ)*Complex.exp (-(k:ℂ)*Complex.I)‖^2 := by
  let z := Complex.exp (-(k:ℂ)*Complex.I)
  let l := 1-1/Wu s u
  let g := 2*u*gam d s/Wu s u^2
  have hck : ck k = z-1 := by dsimp [ck,Setting.ph,z]; congr 2; push_cast; ring
  have hov : ⟪xk q k,(symGate s u).Tf k (ek q k)⟫_ℂ = (g:ℂ)*z*(z-1)/(1-(l:ℂ)*z) :=
    (overlap_fib hd hH h0 htr hs u k).trans (hasSum_overlap d s u k hs).tsum_eq
  have hx : (z-1)*conj (z-1) = (Dk k^2:ℝ) := by
    rw [Complex.mul_conj',show ‖z-1‖ = Dk k from norm_z_sub_one k]; push_cast; rfl
  have hcalc : (z-1)*conj ((g:ℂ)*z*(z-1)/(1-(l:ℂ)*z)) =
      ((g*Dk k^2:ℝ):ℂ)*conj (z/(1-(l:ℂ)*z)) := by
    rw [Complex.ofReal_mul,← hx]; simp only [map_div₀,map_mul,Complex.conj_ofReal]; ring
  rw [← inner_conj_symm ((symGate s u).Tf k (ek q k)) (xk q k),hov,hck,hcalc,Complex.re_ofReal_mul,Complex.conj_re]
  change g*Dk k^2*(z/(1-(l:ℂ)*z)).re = _
  rw [show (z/(1-(l:ℂ)*z)).re = _ from re_z_div k l]; dsimp [l,g]; ring

private lemma dual_charge_overlap (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u k : ℝ) :
    1-(⟪(symGate s u).Tf k (ek q k),ek q k⟫_ℂ).re =
      gam d s*(1+(1-1/Wu s u))/(2*Wu s u)*Dk k^2 /
      ‖1-((1-1/Wu s u:ℝ):ℂ)*Complex.exp (-(k:ℂ)*Complex.I)‖^2 := by
  let l := 1-1/Wu s u
  have hw := one_le_Wu hs u
  have hwp : 0 < Wu s u := by linarith
  have hl : 0 ≤ l := by dsimp [l]; rw [sub_nonneg,div_le_one hwp]; exact hw
  have hl' : l < 1 := by dsimp [l]; linarith [one_div_pos.mpr hwp]
  have hN : 0 < 1-2*l*cos k+l^2 := by
    have hs := mul_le_mul_of_nonneg_left (cos_le_one k) hl
    nlinarith [sq_pos_of_pos (sub_pos.mpr hl')]
  rw [← inner_conj_symm ((symGate s u).Tf k (ek q k)) (ek q k),Complex.conj_re,inner_ek_Tuf hd hH h0 htr hs u k,
    Complex.add_re,Complex.one_re,Complex.re_ofReal_mul,← show l = 1-1/Wu s u from rfl,
    norm_one_sub_sq,Dk_sq,z_eq,re_frac l _ _ (Real.sin_sq_add_cos_sq k) hN]
  rw [show (1-l)^2+l*(2-2*cos k) = 1-2*l*cos k+l^2 by ring]
  field_simp; ring

/-- The two-parameter rapidity row, with both signs optimized. -/
theorem momentum_two_parameter (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u b k : ℝ) :
    |b| * (2*|u| *gam d s/Wu s u^2)*|cos k-(1-1/Wu s u)| -
      gam d s*(1+(1-1/Wu s u))/(2*Wu s u) ≤
    ‖1-((1-1/Wu s u:ℝ):ℂ)*Complex.exp (-(k:ℂ)*Complex.I)‖^2 *
      ∫ ω, xi b ω ∂Ik q k := by
  let W := Wu s u
  let l := 1-1/W
  let G := gam d s
  let N := fun k : ℝ => ‖1-(l:ℂ)*Complex.exp (-(k:ℂ)*Complex.I)‖^2
  let L := fun k : ℝ => |b| * (2*|u| *G/W^2)*|cos k-l| - G*(1+l)/(2*W)
  let R := fun k : ℝ => N k * ∫ ω, xi b ω ∂Ik q k
  change L k ≤ R k
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hR : Continuous R := by
    apply Continuous.mul (show Continuous N by dsimp [N]; fun_prop)
    exact continuous_integral_Ik hH h0 htr (xiB b)
  have hdense : Dense {j : ℝ | Dk j ≠ 0} := Measure.dense_of_ae ae_Dk_ne_zero
  have hclosed := isClosed_le hL hR
  apply (closure_minimal (t:={j | L j ≤ R j}) _ hclosed) (hdense k)
  intro j hj
  have hD : 0 < Dk j := lt_of_le_of_ne (Dk_nonneg _) (Ne.symm hj)
  let e := ek q j
  let T := (symGate (d := d) s u).Tf j
  let g := ck j * ⟪T e,xk q j⟫_ℂ
  let M := ⟪T e,e⟫_ℂ
  have hS (t : ℝ) : charFun (Sk q j) t = ⟪e,(swapBond d).Uf t j e⟫_ℂ := by
    rw [(swapBond d).charFun_Sk htr]; exact ((swapBond d).inner_ek_Uf htr j t).symm
  have hi := integrable_abs_of_ward (Ik_univ hH h0 htr j) (Sk_ward hH h0 htr j)
  have H (v : ℝ) : M.re + v*g.re ≤ 1+Dk j^2*∫ ω, xi v ω ∂Ik q j := by
    have h := operator_moment_dual ((swapBond d).uGroup_Uf j) e ((symGate s u).norm_Tf_le j) (fun t => Tf_Uf s u t j)
      (tendsto_weak_deriv_ek hH h0 htr j (T e)) hS hi v
    rwa [Complex.add_re,Complex.re_ofReal_mul,ward_sqrt hH h0 htr] at h
  have habs : |b| * |g.re| ≤ Dk j^2*(∫ ω,xi b ω ∂Ik q j)+(1-M.re) := by
    rw [← abs_mul,abs_le]
    have hm := H (-b)
    simp only [xi,neg_sq] at hm
    change M.re+-b*g.re ≤ 1+Dk j^2*(∫ ω,xi b ω ∂Ik q j) at hm
    constructor <;> linarith [H b]
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (one_le_Wu hs u)
  have hG : 0 ≤ G := gam_nonneg _ _
  have hl : 0 ≤ l := by dsimp [l]; rw [sub_nonneg,div_le_one hW]; exact one_le_Wu hs u
  have hl1 : l < 1 := by dsimp [l]; linarith [one_div_pos.mpr hW]
  have hN : 0 < N j := by
    dsimp only [N]; rw [norm_one_sub_sq]; nlinarith [sq_pos_of_pos (sub_pos.mpr hl1),mul_nonneg hl (sq_nonneg (Dk j))]
  have hg : g.re = (2*u*G/W^2)*Dk j^2*(cos j-l)/(N j) := dual_overlap hd hH h0 htr hs u j
  have hM : 1-M.re = G*(1+l)/(2*W)*Dk j^2/(N j) := dual_charge_overlap hd hH h0 htr hs u j
  rw [hg,hM,abs_div,abs_of_pos hN,abs_mul,abs_mul,abs_div,abs_mul,abs_mul,abs_two,
    abs_of_nonneg hG,abs_of_nonneg (sq_nonneg W),abs_of_nonneg (sq_nonneg (Dk j))] at habs
  have hm := mul_le_mul_of_nonneg_right habs hN.le
  field_simp [hN.ne'] at hm
  change L j ≤ R j
  dsimp only [L,R]
  apply le_of_mul_le_mul_right (a:=Dk j^2) _ (sq_pos_of_pos hD)
  field_simp
  linarith

end Kpz.Transport
