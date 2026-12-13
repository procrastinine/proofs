module

public import Squeezing.RadiusBonds
public import Squeezing.RadiusLimit

@[expose] public section

/-!
# Arbitrarily slowly increasing range or number of spins per cell
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open Filter DiffuseSpin MixedNoise
open scoped Topology

variable {l x r : ℕ → ℕ} {t : ℕ → ℝ} {n : ℕ → ℕ} {P : ∀ i, Mat (n i)}

/-- A concrete time with no dependence on the total size, namely the
integer part of the (D+4)-th root of the averaging volume. -/
def sample (D : ℕ) (r x : ℕ → ℕ) (i : ℕ) := (root D (slots D (r i) (x i)):ℝ)

theorem sample_window (hg : Tendsto (fun i => slots D (r i) (x i)) atTop atTop) :
    Window D r x (sample D r x) := by
  have ht : Tendsto (sample D r x) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((root_top D).comp hg)
  refine ⟨ht,squeeze_zero' (Eventually.of_forall fun i => by unfold sample; positivity) ?_
    (ht.const_div_atTop 1)⟩
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
  exact root_small D hi

theorem Sequence.scalable (h : Sequence P D r x Δ K) :
    chargeInvariant h.family ∧ polarizedGainWithin h.family (sample D r x) ∧
      Tendsto (fun i => sample D r x i ^ 2 *
        Mixed.cost (GraphCost.quench (H (P i) Δ) (sample D r x i))) atTop (𝓝 (4/(1-Δ)^2)) :=
  ⟨h.invariant,h.polarized (sample_window h.growing),(h.law (sample_window h.growing)).2⟩

variable [∀ i, NeZero (l i)]

theorem triangle_sequence (hd : 0 < D) (e : ∀ i, Fin (n i) ≃ Point D (l i))
    (hr : Tendsto r atTop atTop) (hl : ∀ᶠ i in atTop, r i ≤ l i) (hΔ : Δ < 1) :
    Sequence (fun i => profile (cubeAverage (e i) (r i)) 1) D r (fun _ => 1) Δ
      (stiffness Δ) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hl,hr.eventually (eventually_gt_atTop 0)] with i hi hp
    let : NeZero (r i) := ⟨hp.ne'⟩
    exact triangle_system (e i) hi hΔ
  simpa only [slots,mul_one,Function.comp_def] using
    (tendsto_pow_atTop hd.ne').comp hr

theorem triangular (hd : 0 < D) (e : ∀ i, Fin (n i) ≃ Point D (l i))
    (hr : Tendsto r atTop atTop) (hl : ∀ᶠ i in atTop, r i ≤ l i) (hΔ : Δ < 1)
    (ht : Tendsto t atTop atTop)
    (hw : Tendsto (fun i => t i^(D+3) / (r i:ℝ)^D) atTop (𝓝 0)) :
    Vanishing (fun i => GraphCost.quench
      (H (profile (cubeAverage (e i) (r i)) 1) Δ) (t i)) ∧
    Tendsto (fun i => t i^2 * Mixed.cost (GraphCost.quench
      (H (profile (cubeAverage (e i) (r i)) 1) Δ) (t i))) atTop (𝓝 (4/(1-Δ)^2)) :=
  (triangle_sequence hd e hr hl hΔ).law ⟨ht,by simpa only [slots,mul_one,Nat.cast_pow] using hw⟩

variable [NeZero D] [∀ i, NeZero (x i)]

theorem neighbor_sequence (e : ∀ i, Fin (n i) ≃ Sites D (l i) (x i))
    (hx : Tendsto x atTop atTop) (hΔ : |Δ| < 1) :
    Sequence (fun i => neighborBonds (e i)) D (fun _ => 1) x Δ (stiffness |Δ|) := by
  refine ⟨Eventually.of_forall fun i => neighbor_system (e i) hΔ,?_⟩
  simpa only [slots,one_pow,one_mul] using hx

/-- Nearest-neighbour exchange between cells of increasing spin. The
system size and the spin per cell can grow independently. -/
theorem nearest (e : ∀ i, Fin (n i) ≃ Sites D (l i) (x i))
    (hx : Tendsto x atTop atTop) (hΔ : |Δ| < 1) (ht : Tendsto t atTop atTop)
    (hw : Tendsto (fun i => t i^(D+3) / (x i:ℝ)) atTop (𝓝 0)) :
    Vanishing (fun i => GraphCost.quench (H (neighborBonds (e i)) Δ) (t i)) ∧
    Tendsto (fun i => t i^2 * Mixed.cost
      (GraphCost.quench (H (neighborBonds (e i)) Δ) (t i))) atTop (𝓝 (4/(1-Δ)^2)) :=
  (neighbor_sequence e hx hΔ).law ⟨ht,by simpa only [slots,one_pow,one_mul] using hw⟩

end Cells
end Squeezing.Radius
