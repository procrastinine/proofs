import Kpz.ThermalOrder.EndResponse
import Kpz.ThermalCurrent.ScaledRow
import Kpz.ThermalOrder.Drift

/-!
# All spin directions have the same transport

The spins of a representation of a simple Lie algebra are related by its symmetry. In a chain with an invariant interaction the correlation of two spins is therefore a multiple of the invariant inner
product, and the normalized moments do not depend on the direction.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.CurrentBound
open Kpz.Yangian (One Two ad_apply)
open Kpz.ThermalRegister.Casimir (adjointT adjointT_apply adjointT_irred)
open scoped Topology

variable {d N : ℕ} [NeZero d] {η : Bond d} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

theorem evo_ad {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} (h : Commute H K) (t : ℝ) (X : Matrix ι ι ℂ) : evo H t (adM K X) = adM K (evo H t X) := by
  rw [ad_apply,ad_apply,evo_sub,evo_mul,evo_mul,evo_of_commute h]

/-- An invariant form on the generators is a multiple of the inner product. -/
theorem invariant_form {Z : Fin N → Fin N → ℂ} (h : ∀ a i j, (∑ e, (𝔤.f a i e:ℂ)*Z e j)+∑ e, (𝔤.f a j e:ℂ)*Z i e = 0) : ∃ z : ℂ, ∀ a b, Z a b = if a = b then z else 0 := by
  let M : One N := Matrix.of Z
  have hM (a : Fin N) : M*adjointT 𝔤 a = adjointT 𝔤 a*M := by
    ext i j
    simp only [M,Matrix.mul_apply,of_apply,adjointT_apply,𝔤.f_anti23 a _ i,Complex.ofReal_neg]
    have h₁ := h a i j
    have e₁ : ∑ e, Z i e*(Complex.I*(𝔤.f a j e:ℂ)) = Complex.I*∑ e, (𝔤.f a j e:ℂ)*Z i e := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    have e₂ : ∑ e, Complex.I*(-(𝔤.f a i e:ℂ))*Z e j = -(Complex.I*∑ e, (𝔤.f a i e:ℂ)*Z e j) := by
      rw [mul_sum,← sum_neg_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [e₁,e₂]
    linear_combination Complex.I*h₁
  obtain ⟨z,hz⟩ := adjointT_irred 𝔤 M hM
  refine ⟨z,fun a b => ?_⟩
  have e := congrFun (congrFun hz a) b
  simpa only [M,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] using e

/-- The correlation of two spins on a finite chain is a multiple of the invariant inner product. -/
theorem spin_form (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (β t : ℝ) (n : ℕ) (i j : Fin n) :
    ∃ z : ℂ, ∀ a b, gibbs (η.HZ 0 n) β (loc i (V.T a)*evo (η.HZ 0 n) t (loc j (V.T b))) = if a = b then z else 0 := by
  let H := η.HZ 0 n
  refine invariant_form (𝔤:=𝔤) fun a b c => ?_
  let K := ∑ l : Fin n, loc l (V.T a)
  have hc : η.Conserves (V.T a) := invariant_conserves_basis he hi a
  have hK : Commute H K := η.HZ_comm_total hc 0 n
  have h₀ := gibbs_total_ad 0 β (V.T a) hc (loc i (V.T b)*evo H t (loc j (V.T c)))
  have hb (e : Fin N) : adM (V.T a) (V.T e) = Complex.I•∑ g, (𝔤.f a e g:ℂ)•V.T g := by rw [ad_apply,V.comm]
  have h₁ : adM K (loc i (V.T b)*evo H t (loc j (V.T c))) = adM K (loc i (V.T b))*evo H t (loc j (V.T c))+loc i (V.T b)*adM K (evo H t (loc j (V.T c))) := by
    simp only [ad_apply]
    noncomm_ring
  rw [h₁,← evo_ad hK,total_ad,total_ad,hb,hb,gibbs_add] at h₀
  simp only [loc_smul,loc_sum,evo_smul,evo_combination,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,gibbs_smul,gibbs_sum] at h₀
  rw [← mul_sum,← mul_sum,← mul_add] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left Complex.I_ne_zero

/-- The spin function in the direction `v` is the square of the length of `v` times a common function. -/
theorem finite_direction (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (β t : ℝ) (x : ℤ) (n : ℕ) (hn : x.natAbs ≤ n) : ∃ z : ℝ, ∀ v : Fin N → ℝ, finiteSpin η β (V.act v) t x n = (∑ a, v a^2)*z := by
  obtain ⟨j,hj,-⟩ := inBox_spin_at (1:One d) x n hn
  obtain ⟨z,hz⟩ := spin_form he hi β t (edges n+1) (middle n).castSucc j
  refine ⟨z.re,fun v => ?_⟩
  obtain ⟨j',hj',e⟩ := inBox_spin_at (V.act v) x n hn
  have hjj : j' = j := by
    apply Fin.ext
    unfold offset at hj hj'
    omega
  unfold finiteSpin chainH
  rw [e,hjj]
  have h₁ : gibbs (η.HZ 0 (edges n+1)) β (loc (middle n).castSucc (V.act v)*evo (η.HZ 0 (edges n+1)) t (loc j (V.act v))) = (((∑ a, v a^2:ℝ)):ℂ)*z := by
    simp only [Rep.act,loc_sum,loc_smul,evo_combination,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,gibbs_sum,gibbs_smul,hz,mul_ite,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
    push_cast
    rw [Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [h₁,Complex.re_ofReal_mul]

theorem act_length {v : Fin N → ℝ} (hv : V.act v ≠ 0) : 0 < ∑ a, v a^2 := by
  refine lt_of_le_of_ne (sum_nonneg fun a _ => sq_nonneg _) fun h₀ => hv ?_
  have h₁ := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (v a)).mp h₀.symm
  have h₂ : v = 0 := funext fun a => pow_eq_zero_iff (two_ne_zero) |>.mp (h₁ a (mem_univ a))
  rw [h₂,V.act_zero]

/-- **The moments of the spin do not depend on its direction.** -/
theorem moment_direction (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) {v u : Fin N → ℝ} (hv : V.act v ≠ 0) (hu : V.act u ≠ 0) (β p t : ℝ) :
    physicalMoment η β (V.act v) p t = physicalMoment η β (V.act u) p t := by
  let r := (∑ a, v a^2)/∑ a, u a^2
  have hu₀ := act_length hu
  have hr : r ≠ 0 := (div_pos (act_length hv) hu₀).ne'
  have h (t : ℝ) (x : ℤ) : limUnder atTop (finiteSpin η β (V.act v) t x) = r*limUnder atTop (finiteSpin η β (V.act u) t x) := by
    have h₁ := invariant_spin_limit he hi u hu β t x
    rw [h₁.limUnder_eq]
    refine ((h₁.const_mul r).congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    obtain ⟨z,hz⟩ := finite_direction he hi β t x n hn
    rw [hz,hz]
    simp only [r]
    field_simp
  unfold physicalMoment
  simp_rw [h,← mul_sub,mul_left_comm _ r,tsum_mul_left]
  exact mul_div_mul_left _ _ hr

end Kpz.ThermalOrder
