import Kpz.Fluctuation.Prefix

/-!
# Logarithm of a single-site characteristic function

When several spins act at a site, their exponential factors need
not commute. At second order, cyclicity of the trace removes the
commutators, leaving the square of the sum of the generators.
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

open Kpz.Singlet Asymptotics

def Jet (f : ℝ → Mat (Fin d)) (X : Mat (Fin d)) : Prop :=
  f 0 = 1 ∧ ntr X = 0 ∧ ∃ (g : ℝ → Mat (Fin d)) (Y : Mat (Fin d)),
    (∀ t, HasDerivAt f (g t) t) ∧ g 0 = X ∧ HasDerivAt g Y 0 ∧ ntr Y = ntr (X*X)

variable {f g : ℝ → Mat (Fin d)} {X Y : Mat (Fin d)}

omit [NeZero d] in
lemma Jet.one : Jet (fun _ => 1) (0 : Mat (Fin d)) := by
  refine ⟨rfl,by simp [ntr],fun _ => 0,0,fun t => hasDerivAt_const t _,rfl,
    hasDerivAt_const 0 _,by simp⟩

omit [NeZero d] in
lemma Jet.spin (hx : ntr X = 0) : Jet (expI X) (Complex.I • X) := by
  refine ⟨expI_zero X,by rw [ntr_smul,hx,mul_zero],_,_,hasDerivAt_expI X,?_,
    (hasDerivAt_expI X 0).mul_const (Complex.I • X),?_⟩ <;> simp

omit [NeZero d] in
lemma Jet.mul (hf : Jet f X) (hg : Jet g Y) :
    Jet (fun t => f t * g t) (X+Y) := by
  obtain ⟨hf,hx,F,A,hF,h₁,hA,ha⟩ := hf
  obtain ⟨hg,hy,G,B,hG,h₂,hB,hb⟩ := hg
  refine ⟨by simp only [hf,hg,one_mul],by simp only [ntr_add,hx,hy,add_zero],
    fun t => F t * g t + f t * G t,_,fun t => (hF t).mul (hG t),
    by simp only [h₁,h₂,hf,hg,mul_one,one_mul],
    (hA.mul (hG 0)).add ((hF 0).mul hB),?_⟩
  simp only [h₁,h₂,hf,hg,one_mul,mul_one,add_mul,mul_add,ntr_add,ha,hb,ntr_mul_comm Y X]

omit [NeZero d] in
lemma trace_derivative {t : ℝ} (h : HasDerivAt f X t) :
    HasDerivAt (fun y => ntr (f y)) (ntr X) t := by
  let T := ((ntrL (Fin d)).restrictScalars ℝ).toContinuousLinearMap
  exact T.hasFDerivAt.comp_hasDerivAt t h


lemma scalar_quadratic {u w : ℝ → ℂ} {z : ℂ} (hu : u 0 = 1) (hw : w 0 = 0)
    (hd : ∀ t, HasDerivAt u (w t) t) (he : HasDerivAt w z 0) :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * (u (N:ℝ)⁻¹ - 1)) atTop (𝓝 (z/2)) := by
  let F := fun t : ℝ => u t - (t^2) • (z/2)
  have hF (t : ℝ) : HasDerivAt F (w t - t • z) t := by
    refine ((hd t).sub (((hasDerivAt_id' t).pow 2).smul_const (z/2))).congr_deriv ?_
    simp only [Complex.real_smul,Nat.cast_ofNat,show 2-1 = 1 from rfl,pow_one]
    push_cast
    ring
  have ha := Convex.isLittleO_pow_succ_real (n := 1) (convex_univ (𝕜:=ℝ)) (Set.mem_univ 0)
    (fun t _ => (hF t).hasDerivWithinAt) (by simpa [hw] using he.isLittleO)
  simp only [F,nhdsWithin_univ,sub_zero,hu,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_smul] at ha
  have hb := ha.trans_isBigO (g := _) (k := fun t : ℝ => (t:ℂ)^2)
    (IsBigO.of_bound 1 (.of_forall fun t => by simp))
  have hc := hb.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  rw [← zero_add (z/2)]
  refine (hc.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Function.comp_apply,Pi.inv_apply,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp
  ring

theorem Jet.limit (hf : Jet f X) :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * Complex.log (ntr (f (N:ℝ)⁻¹))) atTop
      (𝓝 (ntr (X*X)/2)) ∧ ∀ᶠ N : ℕ in atTop, ntr (f (N:ℝ)⁻¹) ≠ 0 := by
  obtain ⟨hf,hx,F,A,hF,h₁,hA,ha⟩ := hf
  have h := scalar_quadratic (u := fun t => ntr (f t)) (w := fun t => ntr (F t))
    (by simp [hf,ntr_one]) (by simp [h₁,hx]) (fun t => trace_derivative (hF t))
    (trace_derivative hA)
  have hg := (trace_derivative (hF 0)).continuousAt.tendsto.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  simp only [Function.comp_def,hf,ntr_one] at hg
  have hlog := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hr := (continuousAt_dslope_same.mpr hlog.differentiableAt).tendsto.comp hg
  rw [dslope_same,hlog.deriv,inv_one] at hr
  rw [ha] at h
  refine ⟨?_,hg.eventually_ne one_ne_zero⟩
  have hh := h.mul hr
  rw [mul_one] at hh
  refine hh.congr' (.of_forall fun N => ?_)
  have he := sub_smul_dslope Complex.log 1 (ntr (f (N:ℝ)⁻¹))
  rw [smul_eq_mul,Complex.log_one,sub_zero] at he
  simp only [Function.comp_apply,Pi.inv_apply,mul_assoc,he]

end Kpz.Fluctuation
