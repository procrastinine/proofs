module

public import Squeezing.QuarticThermal
public import Squeezing.QuarticThermalResponse

@[expose] public section

/-!
# Charge fluctuations forced by planar order

On the qubit space, both the intensity of a ladder step and the planar
second moment are bounded by $N^2$. This converts the ladder identity
into a susceptibility inequality for an arbitrary rotationally invariant
background. For $b m^2/N + m^4/N^3$ it applies uniformly down to $b=0$.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open Axial ChainOperators HybridGibbs HybridCasimir HybridQuench
open GuardHilbert Conjecture Exchange
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N}

theorem sqrt_one (hN : 0 < N) : 1 ≤ Real.sqrt N := by
  rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
  exact_mod_cast hN

theorem potential_growth (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b) :
    Growth (potential N b) ((N:ℝ)*Real.sqrt N) (2*b/N+4/((N:ℝ)*Real.sqrt N)) := by
  intro m
  let D := (N:ℝ)*Real.sqrt N
  let x := m + 1/2
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hN) (sqrt_one hN)
  have hD : 0 < D := by linarith
  have h₂ : D^2 = (N:ℝ)^3 := by
    unfold D
    rw [mul_pow,Real.sq_sqrt hn.le]
    ring
  have h₃ : potential N b (m+1) - potential N b m =
      x * (2*b/N + (4*x^2+1)/D^2) := by
    unfold potential x
    rw [h₂]
    ring
  have h₄ : 2*b/N + (4*x^2+1)/D^2 ≤ (2*b/N+4/D)*(1+x^2/D) := by
    have hi : (4*x^2+1)/D^2 ≤ 4/D*(1+x^2/D) := by
      field_simp
      linarith
    linarith only [hi,show 0 ≤ (2*b/N)*(x^2/D) by positivity]
  rw [h₃]
  change x * _ * (D*x/(D+x^2)) ≤ (2*b/N+4/D)*x^2
  calc
    _ = (2*b/N + (4*x^2+1)/D^2) * (D*x^2/(D+x^2)) := by ring
    _ ≤ (2*b/N+4/D)*(1+x^2/D) * (D*x^2/(D+x^2)) :=
      mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by field_simp

theorem intensity_cap (hN : 0 < N) {v : Space N} (hv : ‖v‖ = 1) {m r : ℝ}
    (hm : jz N v = (m:ℂ) • v)
    (hr : ((jx N - Complex.I • transverse N 1 0) *
      (jx N + Complex.I • transverse N 1 0)) v = (r:ℂ) • v) :
    r ≤ (N:ℝ)^2 ∧ r+m ≤ (N:ℝ)^2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : expval (planar N) v = r+m :=
    level_expval _ _ _ hv (planar_eigen hm hr)
  have hq : expval ((jz N)^2) v = m^2 := by
    apply level_expval _ _ _ hv
    change jz N (jz N v) = _
    rw [hm,map_smul,hm,smul_smul,Complex.ofReal_pow,pow_two]
  have hc := HybridCap.casimir_upper v hv
  change expval (planar N + (jz N)^2) v ≤ _ at hc
  rw [form_add,hp,hq] at hc
  constructor <;> nlinarith [sq_nonneg (m+1/2),sq_nonneg m]

theorem charge_nonneg (hK : Rotational K) (F : ℝ → ℝ) (β : ℝ) :
    0 ≤ gibbs (K + profile N F) ((jz N)^2) β := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  obtain ⟨B,E,m,r,hE,hm,_,_⟩ := (spin_ladder N).spectrum hd hK.symmetric hK.z
    (hK.x.add_right (commute_scalar hK.y.symm _).symm)
  rw [square_gibbs B E m hE hm F β]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Planar order requires axial fluctuations, with constants set by the
outward growth of the charge energy and the test scale. -/
theorem growth_bound (hN : 0 < N) (hK : Rotational K) {F : ℝ → ℝ}
    {D c β : ℝ} (hD : 0 < D) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hg : Growth F D c) :
    let H := K + profile N F
    gibbs H (planar N) β ≤ (2+3*(N:ℝ)^2/D+4*β*c*(N:ℝ)^2) *
      (1+gibbs H ((jz N)^2) β) := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,E,m,r,hE,hm,hr,⟨d⟩⟩ := (spin_ladder N).spectrum hd hK.symmetric hK.z
    (hK.x.add_right (commute_scalar hK.y.symm _).symm)
  dsimp only
  rw [planar_gibbs B E m r hE hm hr F β,square_gibbs B E m hE hm F β]
  exact response d hD hc hβ hg (fun i => intensity_cap hN (B.norm_eq_one i) (hm i) (hr i))

/-- A bound valid for every potential obeying the same outward
one-step estimate, with a possible constant loss M. -/
theorem susceptibility_of_growth (hN : 0 < N) (hK : Rotational K)
    {b β M : ℝ} {F : ℝ → ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hg : Growth F ((N:ℝ)*Real.sqrt N) (M*(2*b/N+4/((N:ℝ)*Real.sqrt N)))) :
    let H := K + profile N F
    gibbs H (planar N) β ≤ (5+16*(β*M))*(Real.sqrt N+(N:ℝ)*b) *
      (1+gibbs H ((jz N)^2) β) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (growth_bound hN hK (by positivity : 0 < (N:ℝ)*Real.sqrt N)
    (by positivity : 0 ≤ M*(2*b/N+4/((N:ℝ)*Real.sqrt N))) hβ hg).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (charge_nonneg hK _ _))
  have h₁ : (N:ℝ)^2 / ((N:ℝ)*Real.sqrt N) = Real.sqrt N := by
    field_simp
    rw [Real.sq_sqrt hn.le]
  have he : 2+3*(N:ℝ)^2/((N:ℝ)*Real.sqrt N) +
      4*β*(M*(2*b/N+4/((N:ℝ)*Real.sqrt N)))*(N:ℝ)^2 =
      2+(3+16*(β*M))*Real.sqrt N + 8*(β*M)*b*N := by
    have h₂ : (N:ℝ)^2 / N = N := by field_simp
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linear_combination (3+16*(β*M))*h₁ + (8*(β*M)*b)*h₂
  rw [he]
  linarith only [sqrt_one hN, show 0 ≤ (5+8*(β*M))*(N:ℝ)*b by positivity]

/-- The static signature of the crossover is the sum $b+N^{-1/2}$.
No temperature-dependent parameter is hidden in the charge scale. -/
theorem susceptibility_bound (hN : 0 < N) (hK : Rotational K)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) :
    let H := K + profile N (potential N b)
    gibbs H (planar N) β ≤ (5+16*β)*(Real.sqrt N+(N:ℝ)*b) *
      (1+gibbs H ((jz N)^2) β) := by
  simpa only [one_mul,mul_one] using susceptibility_of_growth hN hK hb hβ
    (show (0:ℝ) ≤ 1 by norm_num) (by rw [one_mul]; exact potential_growth hN hb :
      Growth (potential N b) ((N:ℝ)*Real.sqrt N)
        (1*(2*b/N+4/((N:ℝ)*Real.sqrt N))))

/-- At purely quartic curvature the charge variance in an ordered state
must have order at least $N^{3/2}$ at bounded inverse temperature. -/
theorem quartic_lower (hN : 0 < N) (hK : Rotational K)
    {β p : ℝ} (hβ : 0 ≤ β)
    (hp : p*(N:ℝ)^2 ≤ gibbs (K + profile N (potential N 0)) (planar N) β) :
    p*(N:ℝ)*Real.sqrt N ≤
      (5+16*β)*(1+gibbs (K + profile N (potential N 0)) ((jz N)^2) β) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hn)).mp
  have ht := hp.trans (susceptibility_bound hN hK le_rfl hβ)
  rw [mul_zero,add_zero] at ht
  have he : Real.sqrt N * (p*(N:ℝ)*Real.sqrt N) = p*(N:ℝ)^2 := by
    rw [mul_left_comm,←sq,Real.sq_sqrt hn.le]
    ring
  rw [he]
  linarith only [ht]

end Squeezing.QuarticThermal
