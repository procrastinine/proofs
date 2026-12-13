module

public import Squeezing.WaveLocalizationPropagation

@[expose] public section

/-!
# Absolute row and column growth of polynomially bounded propagators
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

variable {A : Operator ι} {t B p : ℝ}

/-- The constant only depends on the growth, decay and norm bounds. -/
def prefactor (C d σ δ K B : ℝ) :=
  2*size C d δ * B * (1+2*B*K*cost C d σ δ)^(d/(2*δ))

def exponent (d δ p : ℝ) := p + (1+p)*(d/(2*δ))

def Stable (A : Operator ι) (B p : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ‖wave A t‖ ≤ B*(1+t)^p

theorem envelope_growth (hc : 0 ≤ C) (hd : 0 ≤ d) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hs : δ < σ) (hB : 0 ≤ B) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    envelope C d σ δ K (B*(1+t)^p) t ≤
      prefactor C d σ δ K B * (1+t)^(exponent d δ p) := by
  have hz := cost_nonneg (d:=d) hc hs
  have hm := size_nonneg C d δ
  have hx : 1 ≤ 1+t := le_add_of_nonneg_right ht
  have hx' := one_pos.trans_le hx
  have hh : 1+2*t*(B*(1+t)^p)*K*cost C d σ δ ≤
      (1+2*B*K*cost C d σ δ)*(1+t)^(1+p) := by
    rw [add_mul,one_mul,Real.rpow_add hx',Real.rpow_one]
    apply add_le_add
    · exact one_le_mul_of_one_le_of_one_le hx (Real.one_le_rpow hx hp)
    have hr : 0 ≤ 2*B*K*cost C d σ δ * (1+t)^p := by positivity
    linarith only [hr]
  rw [envelope]
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hh (show 0 ≤ d/(2*δ) by positivity))
    (by positivity : 0 ≤ 2*size C d δ*(B*(1+t)^p))).trans_eq
  rw [Real.mul_rpow (by positivity : 0 ≤ 1+2*B*K*cost C d σ δ)
    (by positivity : 0 ≤ (1+t)^(1+p)),prefactor,exponent,Real.rpow_add hx' p ((1+p)*(d/(2*δ))),
    Real.rpow_mul hx'.le]
  ring

theorem polynomial (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hw : Stable A B p) (ht : 0 ≤ t) :
    DiffuseSpin.Schur (fun i j => |entry (wave A t) i j|)
      (prefactor C d σ δ K B * (1+t)^(exponent d δ p)) := by
  have hb (s) (hs' : s ∈ Set.Icc 0 t) : ‖wave A s‖ ≤ B*(1+t)^p :=
    (hw s hs'.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg zero_le_one hs'.1) (add_le_add le_rfl hs'.2) hp) hB)
  exact (propagation g h hk hδ hu hs ht (by positivity) hb).grow
    (envelope_growth g.constant g.degree hk hδ hs hB hp ht)

/-- A linearly stable wave has absolute row and column sums growing
at most as the power 1+d/δ for every 0<δ≤1 with δ<σ. -/
theorem localization (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (hB : 0 ≤ B)
    (hw : ∀ u : ℝ, 0 ≤ u → ‖wave A u‖ ≤ B*(1+u)) (ht : 0 ≤ t) :
    DiffuseSpin.Schur (fun i j => |entry (wave A t) i j|)
      (prefactor C d σ δ K B * (1+t)^(1+d/δ)) := by
  have h' : Stable A B 1 := by simpa only [Stable,Real.rpow_one] using hw
  rw [show 1+d/δ = exponent d δ 1 by unfold exponent; ring]
  exact polynomial g h hk hδ hu hs hB zero_le_one h' ht

/-- Without growth of the Euclidean norm, the dimensional
contribution to the exponent is divided by two. -/
theorem bounded (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (hB : 0 ≤ B)
    (hw : ∀ u : ℝ, 0 ≤ u → ‖wave A u‖ ≤ B) (ht : 0 ≤ t) :
    DiffuseSpin.Schur (fun i j => |entry (wave A t) i j|)
      (prefactor C d σ δ K B * (1+t)^(d/(2*δ))) := by
  have h' : Stable A B 0 := by simpa only [Stable,Real.rpow_zero,mul_one] using hw
  rw [show d/(2*δ) = exponent d δ 0 by unfold exponent; ring]
  exact polynomial g h hk hδ hu hs hB le_rfl h' ht

end Squeezing.WaveLocalization
