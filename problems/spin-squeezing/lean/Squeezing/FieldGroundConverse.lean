module

public import Squeezing.AxialBasis
public import Squeezing.HybridGibbs
public import Squeezing.FieldGroundWindow

@[expose] public section

/-!
# Recovering charge-sector order from a magnetized low-energy state

The trial observable penalizes energy and charge while rewarding planar
order. Minimizing it in a common eigenbasis with the charge finds one
sector retaining order with bounded energy and bounded charge. In particular
this argument does not assume that the order operator commutes with the
Hamiltonian.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridGibbs Exchange
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {E C R a m B : ℝ} {v : Space N}

/-- A variational inequality on the unit sphere extends by homogeneity. -/
theorem unit_lower (h : ∀ w, ‖w‖ = 1 → E ≤ expval H w) (v : Space N) :
    E * ‖v‖^2 ≤ expval H v := by
  by_cases hz : v = 0
  · simp [hz, expval]
  have hp := norm_pos_iff.mpr hz
  have hu : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']
  have hh := h _ hu
  rw [scaled_form, inv_pow, inv_mul_eq_div] at hh
  exact (le_div_iff₀ (by positivity)).mp hh

/-- One may minimize a Hermitian observable within a single charge
sector whenever it commutes with the total charge. -/
theorem charge_ground (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) :
    ∃ (E q : ℝ) (g : Space N), Ground H E g ∧ jz N g = (q : ℂ) • g := by
  have hn : Module.finrank ℂ (Space N)=2^N := by simp [Space, finrank_euclideanSpace, Config]
  obtain ⟨b,e,t,_,he,ht,_⟩ := Axial.triple_basis hn H (jz N) H hs (z_symmetric N) hs
    hc (Commute.refl _) hc.symm
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨e i,t i,b i,⟨hs,b.norm_eq_one _,he _,unit_lower ?_⟩,ht _⟩
  intro w hw
  obtain ⟨j,hj⟩ := trial_above_level H hs b e he w hw
  exact (hi j (Finset.mem_univ _)).trans hj

theorem ground_exists (hs : H.toLinearMap.IsSymmetric) : ∃ E ψ, Ground H E ψ := by
  obtain ⟨b,e,he⟩ := eigenbasis H hs
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨e i,b i,hs,b.norm_eq_one _,he _,unit_lower ?_⟩
  intro w hw
  obtain ⟨j,hj⟩ := trial_above_level H hs b e he w hw
  exact (hi j (Finset.mem_univ _)).trans hj

theorem planar_form (v : Space N) :
    expval (planar N) v = ‖jx N v‖^2 + ‖transverse N 1 0 v‖^2 := by
  rw [← expval_square (x_symmetric N), ← expval_square
    (show (transverse N 1 0).toLinearMap.IsSymmetric from fun u w => transverse_symmetric 1 0 u w)]
  change (inner ℂ v (jx N (jx N v) + transverse N 1 0 (transverse N 1 0 v))).re = _
  rw [inner_add_right, Complex.add_re]
  rfl

theorem planar_charge (N : ℕ) : Commute (planar N) (jz N) := by
  obtain ⟨hxy,hyz,hzx⟩ := HybridCasimir.spin_algebra N
  have hc := (Protection.spin_casimir _ _ _ hxy hyz hzx).2.2
  have hh := hc.sub_left ((Commute.refl (jz N)).pow_left 2)
  rwa [add_sub_cancel_right] at hh

def penalized (H : Op N) (d : ℝ) : Op N :=
  (((N:ℝ)^3 : ℝ) : ℂ) • H + (((N:ℝ)^2 : ℝ) : ℂ) • ((jz N)^2) - ((2*d : ℝ) : ℂ) • planar N

theorem penalty_hermitian (hs : H.toLinearMap.IsSymmetric) (d : ℝ) :
    (penalized H d).toLinearMap.IsSymmetric := by
  have hq : ((jz N)^2).toLinearMap.IsSymmetric := fun u w =>
    ((z_symmetric N) (jz N u) w).trans ((z_symmetric N) u (jz N w))
  have hp : (planar N).toLinearMap.IsSymmetric := fun u w => planar_symm u w
  exact ((LinearMap.IsSymmetric.smul (Complex.conj_ofReal ((N : ℝ)^3)) hs).add
    (LinearMap.IsSymmetric.smul (Complex.conj_ofReal ((N : ℝ)^2)) hq)).sub
      (LinearMap.IsSymmetric.smul (Complex.conj_ofReal (2*d)) hp)

theorem penalty_charge (hc : Commute H (jz N)) (d : ℝ) :
    Commute (penalized H d) (jz N) :=
  ((HybridQuench.commute_scalar hc _).add_left
    (HybridQuench.commute_scalar ((Commute.refl (jz N)).pow_left 2) _)).sub_left
      (HybridQuench.commute_scalar (planar_charge N) _)

theorem penalty_form (H : Op N) (E d : ℝ) (w : Space N) :
    expval (penalized H d) w - (N : ℝ)^3 * E =
    (N : ℝ)^2 * (N*(expval H w - E) + ‖jz N w‖^2) - 2*d*expval (planar N) w := by
  rw [← expval_square (z_symmetric N)]
  change (inner ℂ w ((((N:ℝ)^3 : ℝ):ℂ) • H w + (((N:ℝ)^2 : ℝ):ℂ) • jz N (jz N w) -
    ((2*d : ℝ):ℂ) • planar N w)).re - _ = _
  simp only [expval, inner_sub_right, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul, ContinuousLinearMap.comp_apply]
  ring

def budget (C R a : ℝ) : ℝ := (C+R^2+1)/a

/-- The input may break the symmetry. The output is a charge eigenvector,
with explicit constants uniform in volume. -/
theorem Window.extract (hw : Window H E C R v)
    (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hE : ∀ w, E * ‖w‖^2 ≤ expval H w)
    (hN : 0 < (N : ℝ)) (ha : 0 < a)
    (horder : a * (N : ℝ)^2 ≤ ‖jx N v‖^2) :
    SectorOrder H E (budget C R a) (Real.sqrt (budget C R a)) (a/4) := by
  let d := budget C R a
  have hC : 0 ≤ C := by
    have h := hE v
    rw [hw.unit, one_pow, mul_one] at h
    exact (mul_nonneg hN.le (sub_nonneg.mpr h)).trans hw.excess
  have hd : 0 < d := by unfold d budget; positivity
  have he : d*a = C+R^2+1 := div_mul_cancel₀ _ ha.ne'
  obtain ⟨e,q,g,hg,hq⟩ := charge_ground (penalty_hermitian hs d) (penalty_charge hc d)
  have hmin : expval (penalized H d) g - (N:ℝ)^3*E ≤
      expval (penalized H d) v - (N:ℝ)^3*E := by
    have h := hg.minimum v
    rw [hw.unit, one_pow, mul_one] at h
    rw [hg.mean]
    linarith
  rw [penalty_form, penalty_form] at hmin
  have hv : N*(expval H v-E) + ‖jz N v‖^2 ≤ d*a := by
    rw [he]
    linarith only [hw.excess, pow_le_pow_left₀ (norm_nonneg _) hw.charge 2]
  have hp : a*(N:ℝ)^2 ≤ expval (planar N) v := by
    rw [planar_form]
    exact horder.trans (le_add_of_nonneg_right (sq_nonneg _))
  let G := (N : ℝ)*(expval H g - E)
  have hmain : (N : ℝ)^2 * (G + ‖jz N g‖^2) + d*a*(N : ℝ)^2 ≤
      2*d*expval (planar N) g := by
    dsimp only [G]
    linarith only [hmin, mul_le_mul_of_nonneg_left hv (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left hp hd.le]
  have hG : 0 ≤ G := by
    have h := hE g
    rw [hg.unit, one_pow, mul_one] at h
    exact mul_nonneg hN.le (sub_nonneg.mpr h)
  rw [planar_form, equal_planar hq] at hmain
  have hj : G + ‖jz N g‖^2 ≤ d := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hN)).mp
    have hx := pow_le_pow_left₀ (norm_nonneg _) (x_norm hg.unit) 2
    linarith only [hmain, mul_le_mul_of_nonneg_left hx hd.le,
      show 0 ≤ d*a*(N:ℝ)^2 by positivity]
  refine ⟨g,q,⟨hg.unit, ?_, ?_⟩,hq,?_⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hj
  · exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left hG).trans hj)
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    linarith only [hmain, mul_nonneg (sq_nonneg (N : ℝ)) (add_nonneg hG (sq_nonneg (‖jz N g‖)))]

theorem WindowSqueezing.order (hw : WindowSqueezing H E C R m B)
    (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hE : ∀ w, E * ‖w‖^2 ≤ expval H w)
    (hN : 0 < (N : ℝ)) (hm : 0 < m) :
    SectorOrder H E (budget C R (m^2)) (Real.sqrt (budget C R (m^2))) (m^2/4) := by
  obtain ⟨ψ,hψ,hx,_⟩ := hw
  apply hψ.extract hs hc hE hN (sq_pos_of_pos hm)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  exact hx.trans ((le_abs_self _).trans (mean_le_norm _ hψ.unit))

end Squeezing.FieldGround
