module

public import Squeezing.DiffuseCorrespondence
public import Squeezing.GraphCostBridge
public import Squeezing.Correspondence

@[expose] public section

/-!
# The fully polarized input and the entire interval preceding its readout
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

theorem pure_output (H : Op N) (t : ℝ) : output H 1 t = GraphCost.quench H t := by
  rw [output,←GraphCost.initial,evolve_projector]
  rfl

theorem Protocol.polarized {f : Conjecture.Family} {t : ℕ → ℝ} {d : ℝ}
    (h : Protocol f.H (fun _ => 1) t 1 d) :
    polarizedGainWithin f t := by
  intro ε hε
  obtain ⟨q,hq,hw⟩ := h.gain
  filter_upwards [h.growing.eventually (eventually_ge_atTop 0),hq.eventually_le_const hε,hw,
    h.retained _ (half_pos hε)] with i ht hi hw' hu
  refine ⟨t i,⟨ht,le_rfl⟩,(GraphCost.witness _ _ _).mp ?_,?_⟩
  · rw [←pure_output]
    exact hw'.mono hi
  intro s hs
  have hu' := hu s hs
  rw [pure_output,GraphCost.magnetization_eq] at hu'
  generalize expval (jx (f.sites i)) (Protection.schrodinger (f.H i) s (plusX (f.sites i))) = x at hu' ⊢
  generalize ((f.sites i):ℝ) = a at hu' ⊢
  by_cases ha : a = 0
  · simpa only [ha,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul] using sq_nonneg x
  have hq' : 1-ε ≤ (2/a*x)^2 := by nlinarith only [(abs_le.mp hu').1,sq_nonneg (2/a*x-1)]
  calc
    _ ≤ a^2/4 * (2/a*x)^2 := by gcongr
    _ = x^2 := by field_simp; ring

theorem polarized {f : Conjecture.Family} {T : ∀ i, Mat (f.sites i)}
    (g : Diffuse T c) (hH : ∀ i, f.H i = xxz 0 J Jz (T i)) (hd : Jz ≠ J) :
    polarizedGainWithin f (fun i => sampleTime (T i) J Jz) := by
  apply Protocol.polarized (d:=J-Jz)
  rw [funext hH]
  exact protocol g hd one_pos tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)

open GraphEnergy.Torus

theorem powers_polarized {d : ℕ} {α : ℝ} (hd : 0 < d) (ha : 0 ≤ α) (hb : α ≤ d)
    (hne : Jz ≠ J) :
    polarizedGainWithin (series hd α J Jz)
      (fun i => sampleTime (profile (label hd i) α) J Jz) := by
  exact polarized (f:=series hd α J Jz) (J:=J) (Jz:=Jz) (T:=fun i => profile (label hd i) α)
    (diffuse_le (label hd) (extra_top hd) hd ha hb) (fun _ => rfl) hne

end Squeezing.DiffuseSpin
