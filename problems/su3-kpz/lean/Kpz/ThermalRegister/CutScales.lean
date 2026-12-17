import Kpz.ThermalRegister.CutShells

/-!
# A frequency scale visible at every small momentum

A finite set of candidate frequencies suffices at each register size.
Weak continuity therefore transfers the existence of a good scale from
almost every momentum to every momentum in the open interval. The good
scale may depend on momentum.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Kpz.ThermalTransport

namespace Kpz.ThermalCurrent

variable {X : ThermalTransport.Spectrum}

private lemma choose_costs {A B D : ℝ} (ha : 0 < A) :
    ∃ M K : ℝ, 0 < M ∧ 1 ≤ K ∧ Real.sqrt M * B + 16*M + 2*D/K < A := by
  have h : Continuous (fun t : ℝ => Real.sqrt t * B + 16*t) := by fun_prop
  obtain ⟨M,hm,hM⟩ := (((h.tendsto 0).eventually
    (gt_mem_nhds (show Real.sqrt 0 * B + 16*0 < A by simpa))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  change 0 < M at hM
  change Real.sqrt M * B + 16*M < A at hm
  obtain ⟨K,hK⟩ := exists_gt (max 1 (2*D/(A - (Real.sqrt M * B + 16*M))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hK
  have he := (div_lt_iff₀ (sub_pos.mpr hm)).mp h₂
  refine ⟨M,K,hM,h₁.le,?_⟩
  exact lt_sub_iff_add_lt'.mp ((div_lt_iff₀ (zero_lt_one.trans h₁)).mpr
    (he.trans_eq (mul_comm ..)))

private lemma force {k A B r M D K : ℝ} {s₀ s n : ℕ}
    {F : Realization (X.I k)} (hF : F.CutOverlap k A B r s₀)
    (hM : 0 < M) (hK : 0 < K)
    (hA : Real.sqrt M * B + 16*M + 2*D/K < A)
    (hs : s₀ ≤ s) (hs' : 0 < (s:ℝ)) (hk : |k| *(s:ℝ)^2 ≤ r)
    (hD : (X.I k).real univ ≤ D)
    (hn : K/s ≤ ((2:ℝ)^n * (s:ℝ)⁻¹)^3)
    (hc : ∀ i : ℕ, i ≤ n → let w := (2:ℝ)^i * (s:ℝ)⁻¹
      X.currentMass k (w^3) ≤ M*w^2) : False := by
  obtain ⟨R,hb',ha'⟩ := hF s hs hk
  have he := R.finite_pairing F.group F.spectral hM (inv_pos.mpr hs') n
    (by rw [F.measure]; exact hc)
  have hnorm : ‖F.x‖^2 ≤ D := by rw [← F.spectral.sm_real_univ,F.measure]; exact hD
  have ht : 2*‖F.x‖^2 / ((2:ℝ)^n*(s:ℝ)⁻¹)^3 ≤ 2*D/(K/s) := by
    have : 0 ≤ D := (sq_nonneg _).trans hnorm
    gcongr
  have hq := (ha'.trans he).trans (add_le_add
    (mul_le_mul_of_nonneg_left hb' (by positivity)) (add_le_add le_rfl ht))
  apply not_lt_of_ge hq
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right hA hs')
  field_simp
  ring

private lemma typical {r M : ℝ} {s n : ℕ} {k : ℝ} (hc : Weak X.I)
    (hs : 0 < (s:ℝ)) (hk : |k| *(s:ℝ)^2 < r)
    (h : ∀ i : ℕ, i ≤ n → let w := (2:ℝ)^i * (s:ℝ)⁻¹
      X.currentMass k (2*w^3) < M*w^2) :
    ∀ᶠ j in 𝓝 k, |j| *(s:ℝ)^2 ≤ r ∧
      ∀ i : ℕ, i ≤ n → let w := (2:ℝ)^i * (s:ℝ)⁻¹
        X.currentMass j (w^3) ≤ M*w^2 := by
  refine Eventually.and ?_ ?_
  · exact ((continuous_abs.mul continuous_const).tendsto k).eventually
      (ge_mem_nhds hk)
  refine (eventually_all_finite (finite_Iic n)).mpr ?_
  intro i hi
  let w := (2:ℝ)^i * (s:ℝ)⁻¹
  obtain ⟨g,hg,hg'⟩ := continuous_between hc
    (show w^3 < 2*w^3 by
      have : 0 < w^3 := by unfold w; positivity
      linarith)
  exact ((hg.tendsto k).eventually
    (ge_mem_nhds ((hg' k).2.trans_lt (h i hi)))).mono fun j hj => (hg' j).1.trans hj

/-- At each large register size at least one scale has a current
mass comparable from below with the two-thirds power of its radius. -/
def RecurrentMass (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∃ M K r : ℝ, 0 < M ∧ 0 < K ∧ 0 < r ∧
    ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, |k| * (s:ℝ)^2 < r →
      ∃ t : ℝ, (s:ℝ)⁻¹ ≤ t ∧ t^3 ≤ K/s ∧ M*t^2 ≤ Ψ k (2*t^3)

theorem Overlap.scales (h : Overlap X.I) (hc : Weak X.I) :
    RecurrentMass X.currentMass := by
  obtain ⟨A,B,r,ha,_,hr,s₀,hF⟩ := h
  obtain ⟨D,_,hD⟩ := X.currentBound
  obtain ⟨M,K,hM,hK,hA⟩ := choose_costs (B:=B) (D:=D) ha
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨M,8*K,r,hM,by positivity,hr,?_⟩
  filter_upwards [eventually_ge_atTop s₀,eventually_ge_atTop 1] with s hs hs₁
  have hs₁' : 1 ≤ (s:ℝ) := by exact_mod_cast hs₁
  have hs' : 0 < (s:ℝ) := zero_lt_one.trans_le hs₁'
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n:=2) hs₁'))
    (by norm_num : (1:ℝ)<8)
  have hpow : ((2:ℝ)^(n+1) * (s:ℝ)⁻¹)^3 = 8^(n+1) / (s:ℝ)^3 := by
    rw [mul_pow,inv_pow,← div_eq_mul_inv,← pow_mul,mul_comm (n+1) 3,pow_mul]
    norm_num
  have hends : K/s ≤ ((2:ℝ)^(n+1)*(s:ℝ)⁻¹)^3 ∧
      ((2:ℝ)^(n+1)*(s:ℝ)⁻¹)^3 ≤ 8*K/s := by
    rw [hpow]
    constructor
    · apply le_of_lt
      field_simp
      exact hn'
    · rw [pow_succ]
      field_simp
      linarith only [hn]
  intro k hk
  by_contra! hm
  have hf : ∀ i : ℕ, i ≤ n+1 → let t := (2:ℝ)^i * (s:ℝ)⁻¹
      X.currentMass k (2*t^3) < M*t^2 := by
    intro i hi
    exact hm _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) 3).trans hends.2)
  have hdense : Dense {j | ∃ F : Realization (X.I j), F.CutOverlap j A B r s₀} :=
    Measure.dense_of_ae hF
  obtain ⟨j,⟨hj,hj'⟩,F,hF'⟩ := mem_closure_iff_nhds.mp (hdense k) _ (typical hc hs' hk hf)
  exact force hF' hM hK' hA hs hs' hj (hD j) hends.1 hj'

end Kpz.ThermalCurrent
