module

public import Squeezing.HomogeneousDirections

@[expose] public section

/-!
# Continuity of the optimal transverse cost

An optimal readout at the reference state projects onto the plane
perpendicular to a nearby signal. The normalized projection is defined
throughout a neighborhood because its length at the reference state is
one. This gives the upper bound, while compactness of the directions
gives the lower bound.
-/

noncomputable section
namespace Squeezing.Homogeneous.Direction

open ChainOperators Conjecture Mixed Filter
open scoped Topology

def project (m v : Vector) := v - (pairing v m / square m) • m

theorem orthogonal {m : Vector} (hm : 0 < square m) (v : Vector) :
    pairing (project m v) m = 0 := by
  rw [project,pairing_sub,pairing_left,show pairing m m = square m from rfl,
    div_mul_cancel₀ _ hm.ne',sub_self]

theorem project_at {m v : Vector} (hm : 0 < square m) (hv : pairing v m = 0) :
    Tendsto (fun w => project w v) (𝓝 m) (𝓝 v) := by
  have h₁ : Tendsto (fun w => pairing v w) (𝓝 m) (𝓝 (pairing v m)) :=
    (pairing_continuous.comp (continuous_const.prodMk continuous_id)).tendsto m
  have h₂ := (h₁.div (square_continuous.tendsto m) hm.ne').smul
    (show Tendsto id (𝓝 m) (𝓝 m) from tendsto_id)
  have h₃ := (tendsto_const_nhds (x:=v)).sub h₂
  rw [hv,zero_div,zero_smul,sub_zero] at h₃
  exact h₃

theorem normalize_at {v : Vector} (hv : v ∈ sphere) :
    Tendsto normalize (𝓝 v) (𝓝 v) := by
  change square v = 1 at hv
  have h := (((square_continuous.tendsto v).sqrt).inv₀
    (by rw [hv,Real.sqrt_one]; exact one_ne_zero)).smul
      (show Tendsto id (𝓝 v) (𝓝 v) from tendsto_id)
  rw [hv,Real.sqrt_one,inv_one,one_smul] at h
  exact h

variable {N : ℕ} {ρ : Op N} {q : ℝ}

theorem signal_pos (hp : 0 < square (signal ρ)) :
    ∀ᶠ σ in 𝓝 ρ, 0 < square (signal σ) :=
  ((square_continuous.comp (signal_continuous N)).tendsto ρ).eventually (lt_mem_nhds hp)

theorem lower (hp : 0 < square (signal ρ)) (hq : q < cost ρ) :
    ∀ᶠ σ in 𝓝 ρ, q < cost σ := by
  have hc : IsClosed {σ : Op N | feasible σ q} :=
    (closed N).preimage (continuous_id.prodMk continuous_const)
  have hn : ρ ∈ {σ : Op N | feasible σ q}ᶜ :=
    fun h => hq.not_ge (cost_le (witness_iff.mpr ⟨hp,h⟩))
  filter_upwards [signal_pos hp,hc.isOpen_compl.mem_nhds hn] with σ hσ hf
  by_contra! hh
  obtain ⟨_,v,hv,ho,hr⟩ := witness_iff.mp (attained hσ)
  exact hf ⟨v,hv,ho,hr.trans (mul_le_mul_of_nonneg_right hh hσ.le)⟩

theorem projecting {v : Vector} (hp : 0 < square (signal ρ)) (hv : v ∈ sphere)
    (ho : pairing v (signal ρ) = 0) :
    ∃ f : Op N → Vector, Tendsto f (𝓝 ρ) (𝓝 v) ∧
      ∀ᶠ σ in 𝓝 ρ, f σ ∈ sphere ∧ pairing (f σ) (signal σ) = 0 := by
  let u : Op N → Vector := fun σ => project (signal σ) v
  have hu : Tendsto u (𝓝 ρ) (𝓝 v) := (project_at hp ho).comp ((signal_continuous N).tendsto ρ)
  refine ⟨fun σ => normalize (u σ),(normalize_at hv).comp hu,?_⟩
  have hs : 0 < square v := by rw [show square v = 1 from hv]; exact zero_lt_one
  have h₃ := ((square_continuous.tendsto v).comp hu).eventually (lt_mem_nhds hs)
  filter_upwards [signal_pos hp,h₃] with σ hσ huσ
  refine ⟨normalized (v:=u σ) huσ,?_⟩
  rw [normalize,pairing_left,show pairing (u σ) (signal σ) = 0 from orthogonal hσ v,mul_zero]

theorem cost_lt {v : Vector} (hp : 0 < square (signal ρ)) (hv : v ∈ sphere)
    (ho : pairing v (signal ρ) = 0) (hq : raw ρ v < q*square (signal ρ)) :
    cost ρ < q := by
  refine lt_of_le_of_lt (cost_le (ρ:=ρ) (q:=raw ρ v / square (signal ρ)) ?_)
    ((div_lt_iff₀ hp).mpr hq)
  exact witness_iff.mpr ⟨hp,v,hv,ho,le_of_eq (div_mul_cancel₀ _ hp.ne').symm⟩

theorem raw_limit {v : Vector} {f : Op N → Vector} (hf : Tendsto f (𝓝 ρ) (𝓝 v)) :
    Tendsto (fun σ => raw σ (f σ)) (𝓝 ρ) (𝓝 (raw ρ v)) := by
  have hi : Tendsto (fun σ => σ) (𝓝 ρ) (𝓝 ρ) := Filter.tendsto_id
  have h := ((raw_continuous N).tendsto (ρ,v)).comp (hi.prodMk_nhds hf)
  exact h

theorem scaled_limit (ρ : Op N) (q : ℝ) :
    Tendsto (fun σ => q*square (signal σ)) (𝓝 ρ) (𝓝 (q*square (signal ρ))) :=
  ((square_continuous.comp (signal_continuous N)).tendsto ρ).const_mul q

theorem upper (hp : 0 < square (signal ρ)) (hq : cost ρ < q) :
    ∀ᶠ σ in 𝓝 ρ, cost σ < q := by
  obtain ⟨_,v,hv,ho,hr⟩ := witness_iff.mp (attained hp)
  obtain ⟨f,hf,he⟩ := projecting hp hv ho
  have h₁ := raw_limit hf
  have h₂ := scaled_limit ρ q
  have h₄ := h₁.eventually_lt h₂ (hr.trans_lt (mul_lt_mul_of_pos_right hq hp))
  filter_upwards [signal_pos hp,he,h₄] with σ hσ h hh
  exact cost_lt hσ h.1 h.2 hh

theorem cost_continuous (hp : 0 < square (signal ρ)) : ContinuousAt cost ρ :=
  tendsto_order.mpr ⟨fun _ h => lower hp h,fun _ h => upper hp h⟩

end Squeezing.Homogeneous.Direction
