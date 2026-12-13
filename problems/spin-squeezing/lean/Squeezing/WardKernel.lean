module

public import Squeezing.WardSchmidt

@[expose] public section

/-!
# Reflection bound for a contracted pair of amplitudes

An amplitude is a vector in a Hilbert space of histories for every
choice of initial and final half-system vectors. Contract the two
amplitudes through an arbitrary bounded operator M. The norm of the
result is controlled by the two same-side contractions. Two independent
Schmidt decompositions suffice, so no Hermiticity of the mixed operator
or finite dimension of the history space is needed.
-/

noncomputable section
namespace Squeezing.Ward.Halves
open scoped InnerProductSpace

variable {V F W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Matrix elements of the mixed operator are contractions of two
history amplitudes. The reflected systems use identity contractions. -/
structure Kernel (p : Halves V F) (T L R : V →L[ℂ] V) (M : W →L[ℂ] W) where
  left : F → F → W
  right : F → F → W
  mixed : ∀ x y u v, inner ℂ (p.pair x y) (T (p.pair u v)) =
    inner ℂ (right y v) (M (left x u))
  same_left : ∀ x u, inner ℂ (p.pair x x) (L (p.pair u u)) =
    inner ℂ (left x u) (left x u)
  same_right : ∀ y v, inner ℂ (p.pair y y) (R (p.pair v v)) =
    inner ℂ (right y v) (right y v)

variable {p : Halves V F} {T L R : V →L[ℂ] V} {M : W →L[ℂ] W}

private theorem element (A : V →L[ℂ] V) (v w : V) :
    (inner ℂ v (A w)).re ≤ ‖A‖ * ‖v‖ * ‖w‖ := calc
  _ ≤ ‖inner ℂ v (A w)‖ := Complex.re_le_norm _
  _ ≤ ‖v‖ * ‖A w‖ := norm_inner_le_norm _ _
  _ ≤ ‖v‖ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
  _ = _ := by ring

private theorem pointwise (M : W →L[ℂ] W) (x y : W) (t : ℝ) :
    2*t*(inner ℂ y (M x)).re ≤ ‖M‖ * (t^2*‖x‖^2 + ‖y‖^2) := by
  have ha := (Complex.abs_re_le_norm (inner ℂ y (M x))).trans
    ((norm_inner_le_norm y (M x)).trans
      (mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg y)))
  have hb := (le_abs_self (2*t*(inner ℂ y (M x)).re))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  have h := mul_nonneg (norm_nonneg M) (sq_nonneg (|t| * ‖x‖ - ‖y‖))
  rw [sub_sq, mul_pow, sq_abs] at h
  linear_combination h

theorem packet_element {ι : Type*} [Fintype ι] (p : Halves V F)
    (T : V →L[ℂ] V) (s t : ι → ℝ) (x y u v : ι → F) :
    (inner ℂ (p.packet s x y) (T (p.packet t u v))).re =
      ∑ i, ∑ j, s i*t j*(inner ℂ (p.pair (x i) (y i)) (T (p.pair (u j) (v j)))).re := by
  unfold packet
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_assoc]

private theorem Kernel.packets {ι : Type*} [Fintype ι] (k : Kernel p T L R M)
    {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j) (x y u v : ι → F) (r : ℝ) :
    2*r*(inner ℂ (p.packet s x y) (T (p.packet t u v))).re ≤
      ‖M‖ * (r^2*(inner ℂ (p.packet s x x) (L (p.packet t u u))).re +
        (inner ℂ (p.packet s y y) (R (p.packet t v v))).re) := by
  rw [packet_element, packet_element, packet_element]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [k.mixed, k.same_left, k.same_right, norm_square, norm_square]
  have h := mul_le_mul_of_nonneg_left (pointwise M (k.left (x i) (u j)) (k.right (y i) (v j)) r)
    (mul_nonneg (hs i) (ht j))
  linarith only [h]

variable [FiniteDimensional ℂ F] [Nontrivial F]

private theorem Kernel.quadratic (k : Kernel p T L R M) (a b : V) (r : ℝ) :
    2*r*(inner ℂ a (T b)).re ≤
      ‖M‖ * (r^2 * (‖L‖*‖a‖*‖b‖) + ‖R‖*‖a‖*‖b‖) := by
  obtain ⟨s,x,y,hs,hx,hy,ha⟩ := p.schmidt a
  obtain ⟨t,u,v,ht,hu,hv,hb⟩ := p.schmidt b
  have hax : ‖p.packet s x x‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ha, p.packet_norm hx hx, p.packet_norm hx hy]
  have hay : ‖p.packet s y y‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ha, p.packet_norm hy hy, p.packet_norm hx hy]
  have hbu : ‖p.packet t u u‖ = ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hb, p.packet_norm hu hu, p.packet_norm hu hv]
  have hbv : ‖p.packet t v v‖ = ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hb, p.packet_norm hv hv, p.packet_norm hu hv]
  have hL := element L (p.packet s x x) (p.packet t u u)
  have hR := element R (p.packet s y y) (p.packet t v v)
  rw [hax, hbu] at hL
  rw [hay, hbv] at hR
  have h := k.packets hs ht x y u v r
  rw [← ha, ← hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hL (sq_nonneg _)) hR) (norm_nonneg _))

theorem Kernel.element_sq (k : Kernel p T L R M) (a b : V) :
    (inner ℂ a (T b)).re^2 ≤ ‖M‖^2 * ‖L‖ * ‖R‖ * ‖a‖^2 * ‖b‖^2 := by
  have hd : discrim (‖M‖*‖L‖*‖a‖*‖b‖) (-2*(inner ℂ a (T b)).re) (‖M‖*‖R‖*‖a‖*‖b‖) ≤ 0 := by
    apply discrim_le_zero
    intro r
    linarith only [k.quadratic a b r]
  unfold discrim at hd
  linarith only [hd]

/-- Reflection bound for the operator norm, including non-Hermitian
kernels between the two amplitudes. -/
theorem Kernel.norm_sq (k : Kernel p T L R M) :
    ‖T‖^2 ≤ ‖M‖^2 * ‖L‖ * ‖R‖ := by
  let C := ‖M‖^2 * ‖L‖ * ‖R‖
  have hC : 0 ≤ C := by unfold C; positivity
  change ‖T‖^2 ≤ C
  suffices h : ‖T‖ ≤ Real.sqrt C by
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Real.sq_sqrt hC).le
  apply ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _)
  intro b
  by_cases hz : T b = 0
  · rw [hz, norm_zero]; positivity
  have h := k.element_sq (T b) b
  rw [norm_square] at h
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt hC]
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mp
  unfold C
  linarith only [h]

end Squeezing.Ward.Halves
