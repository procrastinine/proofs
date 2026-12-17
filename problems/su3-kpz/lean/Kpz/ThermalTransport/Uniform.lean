import Kpz.ThermalTransport.Plancherel

/-!
# A uniform estimate in momentum controls every interval test

An auxiliary row may send a local current to a nonlocal vector.
For such a vector a uniform bound on the momentum norm, known only
almost everywhere, implies the same bound for every normalized finite
linear combination of its translates. The argument approximates the
vector by local observables before integrating over momentum. The
integrable error bound avoids any assumption of continuity of the
nonlocal row in momentum.
-/

noncomputable section

open Filter MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {α : Type*} {x : α → G.form.H}
    {A : G.Approximation x} {k : ℝ} {σ : Sampling} {i : α} {M : ℝ}

private theorem square_bound {a b D t : ℝ} (ht : 1 ≤ t)
    (ha : a^2 ≤ M) (hb : b^2 ≤ D / t^2) :
    (a+b)^2 ≤ M + 1/t * (M + 2*D) := by
  have ht₀ := zero_lt_one.trans_le ht
  have h1 : t^2*b^2 ≤ D := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hb
  have h2 : t*b^2 ≤ D :=
    (mul_le_mul_of_nonneg_right (by nlinarith : t ≤ t^2) (sq_nonneg _)).trans h1
  rw [one_div,← div_eq_inv_mul]
  apply le_of_mul_le_mul_left _ ht₀
  rw [mul_add t, mul_div_cancel₀ _ ht₀.ne']
  nlinarith [sq_nonneg (a - t*b),mul_le_mul_of_nonneg_left ha ht₀.le]

theorem Approximation.Good.norm_le {z : (G.momentum k).H}
    (h : A.Good k σ) (hz : G.Resolves k σ (x i) z)
    (hm : ‖z‖^2 ≤ M) (n : ℕ) :
    ‖(G.momentum k).embed (A.a i n)‖^2 ≤ M + 1/((n:ℝ)+1) * (M + 2*A.D k) := by
  have he := le_of_tendsto ((hz.sub (G.resolves_embed k σ (A.a i n))).norm.pow 2) (h i n)
  have h₁ : ‖(G.momentum k).embed (A.a i n)‖ ≤
      ‖z‖ + ‖z - (G.momentum k).embed (A.a i n)‖ := by
    rw [norm_sub_rev,add_comm]
    exact norm_le_norm_sub_add _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    (square_bound (le_add_of_nonneg_left (Nat.cast_nonneg _)) hm he)

/-- Uniform control of one physical vector at almost every momentum,
with the lengths used to obtain that vector. -/
def Approximation.Uniform (A : G.Approximation x) (i : α) (M : ℝ) : Prop :=
  ∀ᵐ k, ∃ (σ : Sampling) (z : (G.momentum k).H),
    A.Good k σ ∧ G.Resolves k σ (x i) z ∧ ‖z‖^2 ≤ M

/-- Every finite test, with arbitrary complex coefficients. -/
theorem Approximation.Uniform.test (h : A.Uniform i M) (c : ℕ → ℂ) (N : ℕ) :
    ‖∑ r ∈ Finset.range N, c r • G.form.T r (x i)‖^2 ≤
      M * ∑ r ∈ Finset.range N, ‖c r‖^2 := by
  have hM : 0 ≤ M := by
    obtain ⟨_,_,_,_,_,hm⟩ := h.exists
    exact (sq_nonneg _).trans hm
  let B := (∑ r ∈ Finset.range N, ‖c r‖)^2
  let S := Ioc (0:ℝ) (2*Real.pi)
  let p (k : ℝ) := ‖multiplier c N k‖^2
  let D (k : ℝ) := B * (M + 2*A.D k)
  have hp : Continuous p := (continuous_multiplier c N).norm.pow 2
  have hi : IntegrableOn p S := (hp.intervalIntegrable 0 _).1
  have hd : IntegrableOn D S := by
    have hc : IntegrableOn (fun _ => M) S := integrableOn_const measure_Ioc_lt_top.ne
    exact (hc.add (A.integrable.const_mul 2)).const_mul B
  have ht (n : ℕ) :
      2*Real.pi * ‖∑ r ∈ Finset.range N, c r • G.form.T r (G.form.embed (A.a i n))‖^2 ≤
        M * (2*Real.pi * ∑ r ∈ Finset.range N, ‖c r‖^2) +
        1/((n:ℝ)+1) * ∫ k in S, D k := by
    rw [← G.integral_translates,← integral_multiplier]
    have hcont := hp.mul (G.continuous_momentum_sq (A.a i n))
    have h₁ : IntegrableOn (fun k => p k * ‖(G.momentum k).embed (A.a i n)‖^2) S :=
      (hcont.intervalIntegrable 0 _).1
    have h₂ := hi.const_mul M
    have h₃ := hd.const_mul (1/((n:ℝ)+1))
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₂ h₃]
    apply integral_mono_ae h₁ (h₂.add h₃)
    filter_upwards [ae_restrict_of_ae h] with k hk
    obtain ⟨σ,z,hσ,hz,hm⟩ := hk
    have hb : p k ≤ B := pow_le_pow_left₀ (norm_nonneg _) (multiplier_bound c N k) _
    have hp₀ : 0 ≤ p k := sq_nonneg _
    have hd₀ := A.nonneg k
    refine (mul_le_mul_of_nonneg_left (hσ.norm_le hz hm n) hp₀).trans ?_
    calc
      _ = M * p k + 1/((n:ℝ)+1) * (p k * (M + 2*A.D k)) := by ring
      _ ≤ M * p k + 1/((n:ℝ)+1) * D k := by unfold D; gcongr
  have hsum := tendsto_finsetSum (Finset.range N) (fun r _ =>
    (((G.form.T r).continuous.tendsto _).comp (A.limit i)).const_smul (c r))
  have hzero := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∫ k in S, D k)
  have hf := le_of_tendsto_of_tendsto' ((hsum.norm.pow 2).const_mul (2*Real.pi))
    (hzero.const_add (M * (2*Real.pi * ∑ r ∈ Finset.range N, ‖c r‖^2))) ht
  rw [zero_mul,add_zero,mul_left_comm M] at hf
  exact le_of_mul_le_mul_left hf (by positivity)

/-- In particular, the old gain used in the next averaging step holds
for every finite wave packet, including momenta outside the original
set of full measure. -/
theorem Approximation.Uniform.packet (h : A.Uniform i M) (θ : ℝ) (N : ℕ) :
    ‖G.equilibrium.packet θ N (x i)‖^2 ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨_,_,_,_,_,hm⟩ := h.exists
    simpa [Equilibrium.packet] using (sq_nonneg _).trans hm
  have h₀ : 0 < (N:ℝ) := by positivity
  rw [Equilibrium.packet_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_pow,inv_pow,Real.sq_sqrt h₀.le,← div_eq_inv_mul,
    div_le_iff₀ h₀]
  simpa only [norm_ph,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using!
    h.test (fun r => ph θ r) N

end Kpz.ThermalTransport.GibbsLimit

