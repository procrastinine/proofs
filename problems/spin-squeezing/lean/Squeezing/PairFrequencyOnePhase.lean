module

public import Squeezing.PairFrequencyOneGapped

@[expose] public section

/-!
# The first nonlinear term of the physical phase

Writing the charge as Z√N/2, the first correction to the linear
phase is cubic in Z. The estimate below separates the fifth-order
remainder of the low frequencies from the cubic contribution of
the gapped array and holds pointwise, before taking charge moments.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {N j₀ G γ W t : ℝ} {d : ℕ} {J b : ι → ℝ}

def phase (N : ℝ) (d : ℕ) (γ W g : ℝ) (J b : ι → ℝ) (a t Z : ℝ) :=
  let x := Z/(2*Real.sqrt N)
  t*x*(a-fieldShift N (freq d γ W) (fun _ => g) t x-fieldShift N J b t x)

def shear (N : ℝ) (d : ℕ) (γ W g : ℝ) (J b : ι → ℝ) (a t : ℝ) :=
  t/2*(a-mu N d γ W g t-shift N J b t)

def cubic (N : ℝ) (d : ℕ) (γ W g t : ℝ) :=
  g^2/2 * (-(U₁ N d γ W g t 0/t^(1-γ)))

theorem cubic_limit {Ns ts : ℕ → ℝ} {ds : ℕ → ℕ} {r : ℝ}
    (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto Ns atTop atTop) (ht : Tendsto ts atTop atTop)
    (hd : Tendsto (fun n => (ds n:ℝ)/Ns n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (ts n)^γ/Ns n) atTop (𝓝 0)) :
    Tendsto (fun n => cubic (Ns n) (ds n) γ W g (ts n)) atTop
      (𝓝 (g^2/2*curvature γ W r g)) :=
  (curvature_limit hγ hu hW hr g hN ht hd hm).const_mul _

theorem phase_grid (hN : 0 < N) (d : ℕ) (γ W g : ℝ) (J b : ι → ℝ) (a t Z : ℝ) :
    Real.sqrt N*phase N d γ W g J b a t Z = t*Z/2 *
      (a - U N d γ W g t (g^2*t^2*Z^2/N) - fieldShift N J b t (Z/(2*Real.sqrt N))) := by
  have hp := Real.sqrt_pos.mpr hN
  have he : 4*g^2*t^2*(Z/(2*Real.sqrt N))^2 = g^2*t^2*Z^2/N := by
    rw [div_pow,mul_pow,Real.sq_sqrt hN.le]
    ring
  unfold phase
  dsimp only
  rw [field_grid,he]
  field_simp

theorem phase_expansion (h : Gapped N j₀ G J b) (hd : 0 < d) (hγ : 0 < γ) (hu : γ < 2)
    (hW : 0 < W) (g a : ℝ) (ht : 0 < t) (Z : ℝ) :
    |Real.sqrt N*phase N d γ W g J b a t Z - shear N d γ W g J b a t*Z
      - cubic N d γ W g t * (t^(4-γ)/N)*Z^3| ≤
        (size γ W (d/N) g*g^4/2)*(t^(6-γ)/N^2)*|Z|^5 +
        (3*G^4/(2*j₀^3))*(t/N)*|Z|^3 := by
  have hN := h.volume
  have hj := h.threshold
  let y := g^2*t^2*Z^2/N
  let x := Z/(2*Real.sqrt N)
  let d₁ := U N d γ W g t y - mu N d γ W g t - U₁ N d γ W g t 0*y
  let d₂ := fieldShift N J b t x - shift N J b t
  have he : Real.sqrt N*phase N d γ W g J b a t Z - shear N d γ W g J b a t*Z
      - cubic N d γ W g t * (t^(4-γ)/N)*Z^3 = -(t*Z/2)*(d₁+d₂) := by
    rw [phase_grid hN,shear,cubic,show 4-γ = (1-γ)+(3:ℕ) by norm_num; ring,
      Real.rpow_add ht,Real.rpow_natCast]
    unfold d₁ d₂ x y
    field_simp
    ring
  have h₁ : |d₁| ≤ size γ W (d/N) g*t^(1-γ)*y^2 :=
    taylor hN hd hγ hu hW g ht (by unfold y; positivity)
  have h₂ : |d₂| ≤ 12*G^4/j₀^3*x^2 := gapped_delta h t x
  rw [he,abs_mul,abs_neg,abs_div,abs_mul t,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by positivity)).trans
  have hx : x^2 = |Z|^2/(4*N) := by
    unfold x
    rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt hN.le]
    ring
  have hy : y = g^2*t^2*|Z|^2/N := by rw [sq_abs]
  rw [hx,hy,show 6-γ = (1-γ)+(5:ℕ) by norm_num; ring,Real.rpow_add ht,Real.rpow_natCast]
  exact le_of_eq (by ring)

end Squeezing.PairNoise.Frequency.One
