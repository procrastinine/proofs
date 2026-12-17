import Kpz.ThermalCurrent.VertexGradeFamily
import Kpz.ThermalCurrent.VertexGradeSingleton
import Kpz.ThermalCurrent.GatePackets
import Kpz.ThermalVertex.GateLoss
import Kpz.LaxFamily.OneSite

/-!
# Uniform singleton loss from growth of spin variance

The tracial single-site block already contributes order s⁻² to
the scalar renewal gap. Only the physical spin multiplicity and
the growth of the register variance are used in addition to each
individual spectral graph.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Sparse Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {τ β : ℝ} {y v : Fin N → ℝ}

variable [NeZero d] {η : Bond d}

theorem graded_loss (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s))
    (he : η.h = toCfg S.h) (hv : S.V.act v ≠ 0) (hV : SingleSpin S.V)
    {lo hi : ℝ} (hl : 0 < lo)
    (hg : ∀ᶠ s : ℕ in atTop, lo*(s:ℝ)^2 ≤ (A₀ s).cT ∧ (A₀ s).cT ≤ hi*(s:ℝ)^2) :
    SingletonLoss η β S.V v A₀ (fun s hs => (X s hs).gate 0) := by
  let c := Real.sqrt ((N:ℝ)*hi)
  let M := max 1 (c * Turn.cost S.V)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hV' := S.cV_pos
  have hC := S.𝔤.Cadj_pos
  refine ⟨S.𝔤.Cadj * S.V.cT / (2*M^2),(∑ b, ‖(v b:ℂ)‖) * c,by positivity,?_⟩
  filter_upwards [hg,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*S.V.cT/lo))] with s h hle hs
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hA : 2*S.V.cT ≤ (A₀ s).cT := by
    refine le_trans ?_ h.1
    rw [mul_comm lo,← div_le_iff₀ hl]
    exact hle.trans (le_self_pow₀ hs' (by decide))
  have hb : Real.sqrt ((N:ℝ) * (A₀ s).cT) ≤ c*s := by
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.2
      (Nat.cast_nonneg N : (0:ℝ) ≤ N))
    rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hh
    exact hh
  obtain ⟨B⟩ := (X s hs).input he hv (lt_of_lt_of_le (by positivity) hA) 0
  refine ⟨⟨B⟩,?_,?_⟩
  · have ht (b : Fin N) := (generator_bound (A₀ s) b).trans hb
    rw [mul_assoc]
    exact spin_bound v ht
  have hm : ‖pairX (A₀ s) S.V‖ ≤ M*s := by
    refine (pair_norm (A₀ s) S.V).trans ?_
    refine (mul_le_mul_of_nonneg_right hb (Turn.cost_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  have ht := spin_singleton hV hV' ((X s hs).intertwines 0) hm hA B β
  rw [div_le_iff₀ (by positivity : 0 < 2*M^2)]
  exact ht.trans_eq (by ring)

end Kpz.ThermalCurrent
