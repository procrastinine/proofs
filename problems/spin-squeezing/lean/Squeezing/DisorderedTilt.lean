module

public import Squeezing.DisorderedSpectrum

@[expose] public section

/-!
# Stability of a disordered equilibrium under an axial tilt

If the isotropic charge variance is at most $N/3$, the positive quartic
and quadratic energy costs at most half the partition sum throughout
$0\le\beta\le1$. Every nonnegative observable grows by at most a factor
of two. The tangent inequality for the tilted partition function will
locate the energy crossing without differentiating the spectrum.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators HybridCasimir HybridGibbs Conjecture GuardHilbert
open QuarticThermal Axial GibbsSymmetry
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N}

def tilted (K : Op N) := K + profile N (potential N 1)

theorem tilted_symmetric (hK : Rotational K) : (tilted K).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪K v + profile N (potential N 1) v,w⟫_ℂ =
    ⟪v,K w + profile N (potential N 1) w⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) (hK.symmetric v w) (profile_symmetric _ _ v w)

theorem tilted_commute (hK : Rotational K) : Commute (tilted K) (jz N) :=
  hK.z.add_left (profile_charge _ _)

theorem isotropic (hK : Rotational K) (β : ℝ) :
    gibbs K (planar N) β = 2*gibbs K ((jz N)^2) β := by
  obtain ⟨hxy,hyz,hzx⟩ := spin_algebra N
  rw [planar_twice _ hK.z, equal_moments _ _ _ _ hK.z hzx hyz,
    equal_moments _ _ _ _ hK.x hxy hzx]

theorem spin_nonnegative (A : Op N) (ha : A.toLinearMap.IsSymmetric) (v : Space N) :
    0 ≤ expval (A^2) v := by
  have he : ⟪A v,A v⟫_ℂ = ⟪v,A (A v)⟫_ℂ := ha v (A v)
  change 0 ≤ (⟪v,A (A v)⟫_ℂ).re
  rw [←he]
  exact inner_self_nonneg (𝕜:=ℂ)

theorem charge_cap {v : Space N} (hv : ‖v‖=1) {m : ℝ}
    (he : jz N v = (m:ℂ) • v) : |m| ≤ (N:ℝ)/2 := by
  have hf : expval (profile N (fun t => |t|)) v = |m| :=
    level_expval _ _ _ hv (profile_eigen _ he)
  rw [←hf]
  apply le_trans _ (profile_const _ v hv).le
  exact profile_compare _ _ (fun _ h => h) _

theorem potential_le (hN : 0 < N) {m : ℝ} (hm : |m| ≤ (N:ℝ)/2) :
    potential N 1 m ≤ 5/4*(m^2/N) := by
  have hr := residual_upper hN (le_refl 1) m hm
  unfold QuarticThermal.residual at hr
  rw [show (1/(4*(N:ℝ)))*m^2 = 1/4*(m^2/N) by ring,
    show (1/(N:ℝ))*m^2 = m^2/N by ring] at hr
  linarith only [hr]

theorem tilt_loss (hN : 0 < N) (E m β : ℝ) (hm : |m| ≤ (N:ℝ)/2) (hβ : β ≤ 1) :
    (N:ℝ)*(Real.exp (-β*E) - Real.exp (-β*(E + potential N 1 m))) ≤
      5/4*(Real.exp (-β*E)*m^2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu : β*potential N 1 m ≤ 5/4*(m^2/N) := by
    apply le_trans _ (potential_le hN hm)
    exact mul_le_of_le_one_left (by unfold potential; positivity) hβ
  have hv := Real.add_one_le_exp (-β*potential N 1 m)
  have hx := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-β*potential N 1 m) ≤
    5/4*(m^2/N) by linarith only [hu,hv]) (Real.exp_pos (-β*E)).le
  rw [mul_add,Real.exp_add,←mul_one_sub]
  apply (mul_le_mul_of_nonneg_left hx hn.le).trans_eq
  field_simp

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem weights_pos (E : ι → ℝ) (β : ℝ) : 0 < ∑ i,weights E β i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem tangent {H : Op N} (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ)
    (he : ∀ i,H (B i) = (E i:ℂ) • B i) (β γ : ℝ) :
    (1+(β-γ)*gibbs H H β)*(∑ i,weights E β i) ≤ ∑ i,weights E γ i := by
  rw [gibbs_diagonal H H β B E he]
  simp_rw [level_expval _ _ _ (B.norm_eq_one _) (he _)]
  change (1 + (β-γ)*((∑ i, weights E β i * E i)/(∑ i,weights E β i))) * _ ≤ _
  rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (weights_pos E β).ne',
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((β-γ)*E i))
    (Real.exp_pos (-β*E i)).le
  rw [←Real.exp_add,show -β*E i + (β-γ)*E i = -γ*E i by ring] at h
  unfold weights
  linarith only [h]

theorem compare {H : Op N} (B : OrthonormalBasis ι ℂ (Space N)) (E F : ι → ℝ)
    (he : ∀ i,K (B i) = (E i:ℂ) • B i) (hf : ∀ i,H (B i) = (F i:ℂ) • B i)
    (β : ℝ) (hw : ∀ i, weights F β i ≤ weights E β i)
    (hz : (∑ i,weights E β i)/2 ≤ ∑ i,weights F β i)
    (A : Op N) (ha : ∀ v, 0 ≤ expval A v) :
    gibbs H A β ≤ 2*gibbs K A β := by
  rw [gibbs_diagonal H A β B F hf,gibbs_diagonal K A β B E he]
  have hu : 0 < (∑ i,weights E β i)/2 := half_pos (weights_pos E β)
  apply (div_le_div₀
    (Finset.sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (ha (B i))))
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (ha (B i))))
    hu hz).trans_eq
  unfold weights
  ring

theorem tilt_partition (hN : 0 < N) {E m : ι → ℝ} {β : ℝ}
    (hb : β ≤ 1) (hm : ∀ i, |m i| ≤ (N:ℝ)/2)
    (hq : (∑ i,weights E β i * m i^2) ≤ (N:ℝ)/3 * (∑ i,weights E β i)) :
    (∑ i,weights E β i)/2 ≤ ∑ i,weights (fun j => E j + potential N 1 (m j)) β i := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht (i) : (N:ℝ)*(weights E β i -
      weights (fun j => E j + potential N 1 (m j)) β i) ≤ 5/4*(weights E β i*m i^2) :=
    tilt_loss hN _ _ _ (hm i) hb
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib] at h
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h,hq,mul_pos hn (weights_pos E β)]

/-- A common partition function for all temperature comparisons. -/
theorem Statistics.tilt {Z : ℝ → ℝ} (hs : Statistics K Z) (hK : Rotational K)
    (hN : 0 < N) :
    ∃ W : ℝ → ℝ, ∀ β ∈ Set.Icc (0:ℝ) 1,
      0 < Z β ∧ Z β/2 ≤ W β ∧ W β ≤ Z β ∧
      gibbs (tilted K) (planar N) β ≤ 4*(N:ℝ)/3 ∧
      gibbs (tilted K) ((jz N)^2) β ≤ 2*(N:ℝ)/3 ∧
      ∀ γ, (1+(β-γ)*gibbs (tilted K) (tilted K) β)*W β ≤ W γ := by
  obtain ⟨B,E,m,he,hm,hstat⟩ := hs
  let : NeZero (2^N) := ⟨by positivity⟩
  let F i := E i + potential N 1 (m i)
  have hf : ∀ i, tilted K (B i) = (F i:ℂ) • B i :=
    profile_eigenbasis B E m he hm _
  refine ⟨fun β => ∑ i, weights F β i,?_⟩
  intro β hβ
  obtain ⟨ha,_,hq⟩ := hstat β
  have hw (i) : weights F β i ≤ weights E β i :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_add_of_nonneg_right (by unfold potential; positivity)) (neg_nonpos.mpr hβ.1))
  have hz : (∑ i,weights E β i)/2 ≤ ∑ i,weights F β i :=
    tilt_partition hN hβ.2 (fun i => charge_cap (B.norm_eq_one _) (hm i)) (ha.symm ▸ hq)
  have hc := compare B E F he hf β hw hz
  have h₀ : gibbs K ((jz N)^2) β ≤ (N:ℝ)/3 := by
    have hu (i) : expval ((jz N)^2) (B i) = m i^2 := by
      apply level_expval _ _ _ (B.norm_eq_one i)
      change jz N (jz N (B i)) = _
      rw [hm,map_smul,hm,smul_smul,Complex.ofReal_pow,pow_two (m i:ℂ)]
    rw [gibbs_diagonal _ _ _ B E he]
    simp_rw [hu]
    exact (div_le_iff₀ (weights_pos E β)).mpr (by rw [ha]; exact hq)
  rw [←ha]
  refine ⟨weights_pos _ _,hz,Finset.sum_le_sum (fun i _ => hw i),?_,?_,tangent B F hf β⟩
  · have hp := hc (planar N) (fun v => by
      rw [planar,form_add]
      exact add_nonneg (spin_nonnegative _ jx_symmetric v)
        (spin_nonnegative _ (transverse_symmetric 1 0) v))
    rw [isotropic hK] at hp
    linarith only [hp,h₀]
  · linarith only [hc _ (spin_nonnegative _ (spin_ladder N).symmetric),h₀]

end Squeezing.Disordered
