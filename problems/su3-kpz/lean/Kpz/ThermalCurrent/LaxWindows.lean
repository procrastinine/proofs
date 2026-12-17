import Kpz.ThermalCurrent.GateWindows
import Kpz.ThermalCurrent.LaxResponse
import Kpz.ThermalCurrent.Applications
import Kpz.ThermalCurrent.VertexOutside
import Kpz.ThermalCurrent.VertexInside
import Kpz.ThermalRegister.LaxBuffer
import Kpz.Rows.Commute
import Kpz.Yangian.Sutherland

/-!
# Thermal transport from finite scattering estimates

For a two-eigenvalue family the lower estimate uses a large multiple
of the auxiliary width as rapidity. For the upper estimate one can use
the same family at zero rapidity. The local commutator identity follows
from the differentiated intertwining equation in either case.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β σ : ℝ}
  {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] {F : LaxData S ι}
  {v y : Fin N → ℝ} {q : One d}

theorem lax_slide (he : η.h = toCfg S.h) (h₁ : F.R1) (h₂ : F.R2) (h₈ : F.R8)
    (u : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s hs, ∃ T : Train η (laxGate F h₁ s hs (u s)), T.B * s ≤ B := by
  obtain ⟨C,_,hc⟩ := lax_train_eventually F h₁ he h₂ h₈
  let P (s : ℕ) (b : ℝ) := ∀ hs, ∃ T : Train η (laxGate F h₁ s hs (u s)), T.B * s ≤ b
  have ha (s : ℕ) : ∃ b, P s b := by
    by_cases hs : 1 ≤ s
    · obtain ⟨T,_⟩ := lax_train F h₁ hs (u s) he h₂
      exact ⟨_,fun _ => ⟨T,le_rfl⟩⟩
    exact ⟨0,fun h => (hs h).elim⟩
  have hm (s : ℕ) : Monotone (P s) := by
    intro b b' h h' hs
    obtain ⟨T,hT⟩ := h' hs
    exact ⟨T,hT.trans h⟩
  obtain ⟨B,hB,h⟩ := GateBounds.of_eventually (P := P) (b := C)
    (hc.mono fun s hh hs => hh hs (u s)) ha hm
  exact ⟨B,hB.le,h⟩

theorem lax_loss (he : η.h = toCfg S.h) (hx : F.κX ≠ 0)
    (h₁ : F.R1) (h₅ : F.R5) (h₈ : F.R8) (hv : S.V.act v ≠ 0) :
    SingletonLoss η β S.V v F.aux (fun s hs => laxGate F h₁ s hs 0) := by
  obtain ⟨H⟩ := family_size F h₈
  have hκ := lax_kappa_pos F hx
  refine ⟨F.κ / H.hi,H.spinCost v,div_pos hκ H.hi_pos,?_⟩
  filter_upwards [H.eventually_good] with s h hs
  obtain ⟨B⟩ := lax_input F h₁ hs 0 he h₅ h.variance hv
  refine ⟨⟨B⟩,h.spin v,le_trans ?_ (mul_le_mul_of_nonneg_left
    (singleton_gap F h₁ hs 0 hκ h.valid β B) (sq_nonneg (s:ℝ)))⟩
  rw [zero_pow (by decide : 2 ≠ 0),zero_add,← mul_div_assoc]
  rw [div_le_div_iff₀ H.hi_pos (hκ.trans_le h.valid)]
  exact (mul_le_mul_of_nonneg_left h.wu hκ.le).trans_eq (by ring)

open Kpz.ThermalRegister

/-- Algebraic data used in the two-eigenvalue proof. The coupling to
the physical bond is tested separately. A real basis need only be
adapted to one nonzero spin, which may differ from the observed spin. -/
structure ThermalFamily (F : LaxData S ι) : Prop where
  coupling : F.κX ≠ 0
  square : F.R1
  exchange : F.R3
  absorption : F.R5
  reality : ∃ y, y ≠ 0 ∧ F.R6 y
  growth : F.R8
  sectors : ∃ p : ℕ, (∀ s, 1 ≤ s → Fintype.card (ι s) ≤ (s+1)^p) ∧
    ∀ s, 1 ≤ s → RatioCriterion (F.aux s) (((s:ℝ)+1)^p)

/-- Both finite-interval estimates hold for every inverse temperature.
The constants in the passage to the infinite chain may depend on it. -/
theorem lax_windows (he : η.h = toCfg S.h) (hf : ThermalFamily F) (h₂ : F.R2)
    (hv : S.V.act v ≠ 0) :
    AveragingGates η β S.V v F.aux (fun s hs => laxGate F hf.square s hs 0) := by
  obtain ⟨y,hy,h₆⟩ := hf.reality
  obtain ⟨p,hd,hr⟩ := hf.sectors
  obtain ⟨K,hK,hb⟩ := lax_buffer he β hf.square hf.absorption hd hr
  refine ⟨fun _ hs => lax_rotates F hf.square hs 0,
    lax_slide he hf.square h₂ hf.growth (fun _ => 0),
    fun _ _ hs ht => lax_Trow_comm F hf.square hf.exchange hs ht,
    ⟨K,6*p+1,zero_lt_one.trans_le hK,hb⟩,
    lax_loss he hf.coupling hf.square hf.absorption hf.growth hv,?_,?_⟩
  · obtain ⟨C,θ,hC,hθ,hθ',hi⟩ := inside_bound he hf.square hf.coupling hf.growth v
    exact ⟨C,θ,4,hC.le,hθ,hθ',hi.mono fun _ h hs => h hs β⟩
  obtain ⟨D,hD,hO⟩ := outside_bound he hf.square h₂ hf.coupling hf.absorption h₆ hy hf.growth v
  exact ⟨D,5,hD.le,hO.mono fun _ h hs => h hs β⟩

/-- A single two-site test gives all the transport exponents. The
auxiliary hypotheses concern finite matrices and do not refer to
the thermal state, a current bound or a long-time limit. -/
theorem lax_transport (he : η.h = toCfg S.h) (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y)) (hv : S.V.act v ≠ 0)
    (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  have h₂ := (r2_iff hf.coupling hf.square hf.growth hy).mpr ht
  have hp := passes_of_direction he S.h_inv hy ht (div_ne_zero (by norm_num) hf.coupling) hv
  exact hp.transport ((lax_windows he hf h₂ hv).packets _ he S.h_inv hv)
    (lax_responses _ he hy ht hv hf.coupling hf.square h₂ hf.absorption hf.growth)

end Kpz.ThermalCurrent
