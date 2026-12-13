module

public import Squeezing.WaveLocalizationColumn

@[expose] public section

/-!
# Propagation bounds for any known norm envelope
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

variable {A : Operator ι} {G t L B p : ℝ}

/-- The radius is chosen so that the weight commutator makes at
most half of the maximum weighted norm on the interval. -/
def reach (C d σ δ K G t : ℝ) := (1+2*t*G*K*cost C d σ δ)^(1/δ)

def envelope (C d σ δ K G t : ℝ) :=
  2*size C d δ * G * (1+2*t*G*K*cost C d σ δ)^(d/(2*δ))

theorem reach_ge (hc : 0 ≤ C) (hk : 0 ≤ K) (hδ : 0 < δ) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) :
    1 ≤ reach C d σ δ K G t := by
  have hz := cost_nonneg (d:=d) hc hs
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem reach_bound (hc : 0 ≤ C) (hk : 0 ≤ K) (hδ : 0 < δ) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) :
    t*G*(K*cost C d σ δ*(reach C d σ δ K G t)^(-δ)) ≤ 1/2 := by
  have hz := cost_nonneg (d:=d) hc hs
  have hu : 0 < 1+2*t*G*K*cost C d σ δ := by positivity
  rw [reach,←Real.rpow_mul hu.le,show 1/δ*(-δ) = -1 by field_simp,Real.rpow_neg hu.le,
    Real.rpow_one]
  field_simp
  linarith

theorem envelope_eq (hc : 0 ≤ C) (hk : 0 ≤ K) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) :
    envelope C d σ δ K G t = 2*size C d δ * G * (reach C d σ δ K G t)^(d/2) := by
  have hz := cost_nonneg (d:=d) hc hs
  rw [envelope,reach,←Real.rpow_mul (by positivity : 0 ≤ 1+2*t*G*K*cost C d σ δ),
    show 1/δ*(d/2) = d/(2*δ) by ring]

omit [PseudoMetricSpace ι] in
theorem adjoint_bound (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G) :
    ∀ u ∈ Set.Icc 0 t, ‖wave (ContinuousLinearMap.adjoint A) u‖ ≤ G := by
  intro u hu
  rw [wave_adjoint,LinearIsometryEquiv.norm_map]
  exact hw u hu

theorem propagation (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G) :
    DiffuseSpin.Schur (fun i j => |entry (wave A t) i j|) (envelope C d σ δ K G t) := by
  have hr := reach_ge (d:=d) g.constant hk hδ hs ht hG
  have hb := reach_bound (d:=d) g.constant hk hδ hs ht hG
  rw [envelope_eq g.constant hk hs ht hG]
  refine ⟨?_,fun _ _ => abs_nonneg _,?_,column g h hk hδ hu hs ht hG hw hr hb⟩
  · have hp := one_pos.trans_le hr
    have hf := size_nonneg C d δ
    positivity
  intro i
  have hh := column g h.adjoint hk hδ hu hs ht hG (adjoint_bound hw) hr hb i
  simp only [wave_adjoint,entry_adjoint] at hh
  exact hh

theorem propagation_tail (g : Growth ι C d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hw : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G)
    (x : ι) (hL : reach C d σ δ K G t ≤ L) :
    let S := univ.filter fun i => L ≤ dist i x
    let E := envelope C d σ δ K G t*(reach C d σ δ K G t/L)^δ
    (∑ i ∈ S, |entry (wave A t) i x|) ≤ E ∧
    (∑ j ∈ S, |entry (wave A t) x j|) ≤ E := by
  have hr := reach_ge (d:=d) g.constant hk hδ hs ht hG
  have hb := reach_bound (d:=d) g.constant hk hδ hs ht hG
  rw [envelope_eq g.constant hk hs ht hG]
  refine ⟨tail g h hk hδ hu hs ht hG hw hr hb x hL,?_⟩
  have hh := tail g h.adjoint hk hδ hu hs ht hG (adjoint_bound hw) hr hb x hL
  simp only [wave_adjoint,entry_adjoint] at hh
  exact hh

end Squeezing.WaveLocalization
