module

public import Quench.Protocol.Polarization

/-!
# A detector from a moving vector

During the extra pulse the squared displacement of the state is
linear in the pulse length. The mixed estimate consequently gives
a power equal to half its displacement exponent. We add the error
from free evolution of the detector separately, so the two powers
may differ.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {ι X : Type*} {l : Filter ι} {q ν C K R s : ℝ}

def variationError (C K R q ν s : ℝ) :=
  C * 2 ^ (q+1) * (Real.sqrt K) ^ q * s ^ (q/2) + R * s ^ ν

theorem variationError_small (hq : 0 < q) (hν : 0 < ν) (C K R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) r, variationError C K R q ν s ≤ δ := by
  have hc : Continuous (variationError C K R q ν) :=
    (continuous_const.mul (Real.continuous_rpow_const (half_pos hq).le)).add
      (continuous_const.mul (Real.continuous_rpow_const hν.le))
  have hz : variationError C K R q ν 0 = 0 := by
    simp [variationError,Real.zero_rpow hν.ne',Real.zero_rpow (half_pos hq).ne']
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0).eventually
    (gt_mem_nhds (show variationError C K R q ν 0 < δ by rwa [hz])))
  refine ⟨min a 1 / 2,⟨half_pos (lt_min ha one_pos),?_⟩,?_⟩
  · linarith [min_le_right a (1:ℝ)]
  intro t ht
  have hh : t ∈ Metric.ball (0:ℝ) a := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt (by linarith [min_le_left a (1:ℝ)])
  exact (hs hh).le

def VectorProbe (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℝ → ℂ) (a : ℂ) (C K R q ν s : ℝ) :=
  ∃ (T : H →ₗ[ℂ] H) (x y : H), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖y-x‖^2 ≤ K*s ∧
    Coherent T x (y-x) C q ∧ ‖⟪x,T x⟫_ℂ - a‖ ≤ R*s^ν ∧
    HasDerivAt f (-I * ⟪x,T y⟫_ℂ) s

theorem VectorProbe.rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ℝ → ℂ} {a : ℂ} (h : VectorProbe H f a C K R q ν s)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hq : 0 < q) (hs : 0 ≤ s) :
    ∃ z : ℂ, HasDerivAt f (-I*z) s ∧ ‖z-a‖ ≤ variationError C K R q ν s := by
  obtain ⟨T,x,y,hx,hy,hd,hc',hr,hf⟩ := h
  refine ⟨_,hf,(norm_sub_le_norm_sub_add_norm_sub _ ⟪x,T x⟫_ℂ _).trans (add_le_add ?_ hr)⟩
  have h2 : ‖y-x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hh := Real.le_sqrt_of_sq_le hd
  rw [Real.sqrt_mul hk] at hh
  simpa using hc'.increment hc hq hx h2 (Real.sqrt_nonneg K) hs hh

variable [TopologicalSpace X] {A : ι → X → ℂ} {E : ι → X → ℝ → ℂ}

theorem probe_of_vectors (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (hq : 0 < q) (hν : 0 < ν)
    (hs : ∀ s, Stable l (fun i x => E i x s))
    (hv : ∀ x, ∃ V ∈ 𝓝 x, ∃ C K R : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ i in l, ∀ y ∈ V,
      ∀ s ∈ Icc (0:ℝ) 1, VectorProbe (H i) (E i y) (A i y) C K R q ν s) :
    Probe l E A where
  stable := hs
  derivative x δ hδ := by
    obtain ⟨V,hV,C,K,R,hC,hK,h⟩ := hv x
    obtain ⟨r,hr,ht⟩ := variationError_small hq hν C K R hδ
    refine ⟨V,hV,r,hr.1,h.mono fun i hi y hy s hs => ?_⟩
    obtain ⟨z,hz,hb⟩ := (hi y hy s ⟨hs.1,hs.2.trans hr.2.le⟩).rate hC hK hq hs.1
    exact ⟨z,hz,hb.trans (ht s hs)⟩

end Quench.Protocol
end
