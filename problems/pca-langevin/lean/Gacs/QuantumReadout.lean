import Gacs.QuantumLocal
import Gacs.Registers
import Gacs.Collective

/-!
# Decoding a noisy circuit

The square-norm estimates below refer directly to the complete output vector.
For North-East-Centre voting the argument needs no hypothesis about a classical
stability theorem. For the one-dimensional clock the input is exactly the
existence of the two trajectories of Gács's 1986 theorem.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace Experiment

/-- The rate in the collective decoder is the square of the reciprocal amplitude weight. -/
theorem collective_cost : ((↑((52 ^ 6 : ℝ≥0)⁻¹) : ℝ≥0∞) ^ 2) = collectiveRate := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by unfold collectiveRate; finiteness)).mp
  norm_num [collectiveRate, ENNReal.toReal_pow]

variable {m : ℕ} [NeZero m]
  {w : Wiring (ZMod m × ZMod m) Bool Ω (fun _ => necStepTorus m)}
  (e : Experiment w (fun _ => true))

/-- Exponential suppression of a wrong or tied majority on any row or the whole torus
through the first `H` outputs, when all these outputs are recorded. The initial state
on the input sites has value true. -/
theorem majority_until (hm : 2 ≤ m) (hb : e.Budget (52 ^ 6))
    (H : ℕ) (hs : ∀ t < H, ∀ x, w.active t x) :
    (↑(‖select {a | ∃ t < H, majorityFailure (fun x => w.record t x a) ∨
        ∃ j : ZMod m, probeFailure (fun x => w.record t x a) (fun _ => j)}
        e.output‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤
      ((H * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (199 / 200) ^ m +
        ((H + m) * (m * m) : ℕ) * ENNReal.ofReal (1/2) ^ m := by
  have hp := e.productBounded (by norm_num) hb
  rw [collective_cost] at hp
  have h := toom_nec_torus_majority_until
    (violSetT (fun _ => necStepTorus m)) id e.law hm hp e.start
    (Filter.Eventually.of_forall fun η t x h ht => by
      rw [id, show η (t+1) x = necStepTorus m (η t) x from not_not.mp h]
      exact ht) H
  rw [e.readout] at h
  have he (t : ℕ) (ht : t < H) (a : Ω) :
      w.history (fun _ => true) a (t+1) = (fun x => w.record t x a) :=
    funext fun x => w.history_record _ _ (hs t ht x)
  refine le_trans (le_of_eq ?_) h
  congr 5
  ext a
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, id]
  exact exists_congr fun t => and_congr_right fun ht => by rw [he t ht a]

/-- An end-of-run measurement alone suffices for a collective guarantee at that time. -/
theorem majority (hm : 2 ≤ m) (hb : e.Budget (52 ^ 6))
    (t : ℕ) (hs : ∀ x, w.active t x) :
    (↑(‖select {a | majorityFailure (fun x => w.record t x a)} e.output‖₊ ^ 2 : ℝ≥0) :
      ℝ≥0∞) ≤ m * ENNReal.ofReal (199 / 200) ^ m +
        ((t + m) * (m * m) : ℕ) * ENNReal.ofReal (1/2) ^ m := by
  have hp := e.productBounded (by norm_num) hb
  rw [collective_cost] at hp
  have h := toom_nec_torus_majority
    (violSetT (fun _ => necStepTorus m)) id e.law hm hp e.start
    (Filter.Eventually.of_forall fun η t x h ht => by
      rw [id, show η (t+1) x = necStepTorus m (η t) x from not_not.mp h]
      exact ht) t
  rw [e.readout] at h
  have he (a : Ω) : w.history (fun _ => true) a (t+1) = (fun x => w.record t x a) :=
    funext fun x => w.history_record _ _ (hs x)
  refine le_trans (le_of_eq ?_) h
  congr 5
  ext a
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, id, he]

end Experiment

open Registers

/-- For any period, a fixed alphabet, rule, decoder and family of initial configurations.
The inequality is for the actual output coefficient mass on the wrong bit. The threshold
is independent of the number of periods, the size of the bath and the observed site. -/
theorem clock_output (hg : Gacs1986Theorem) (p : ℕ) [NeZero p] :
    ∃ (m : ℕ) (f : Rule (Fin m)) (D : Fin m → Bool) (ξ : (ZMod p → Bool) → ℤ → Fin m),
      ∀ δ : ℝ, 0 < δ → ∃ z : ℝ≥0, 1 ≤ z ∧
      ∀ (b : ZMod p → Bool) (Ω : Type) [Fintype Ω] [DecidableEq Ω]
        (w : Wiring ℤ (Fin m) Ω (fun _ => f.step)) (e : Experiment w (ξ b)),
        e.Budget z → ∀ (k : ℕ) (x : ℤ), w.active (2*k+1) x →
          (↑(‖select {a | D (w.record (2*k+1) x a) ≠ b (-(↑(k+1 : ℕ)))}
            e.output‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
  obtain ⟨m, f, D, ξ, h⟩ := clocks_of_gacs1986 hg p
  refine ⟨m, f, D, ξ, ?_⟩
  intro δ hδ
  obtain ⟨ρ, hρ, hh⟩ := h δ hδ
  let r := NNReal.sqrt ρ.toNNReal
  have hr : 0 < r := NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr hρ)
  let z := max 1 r⁻¹
  have hz : 1 ≤ z := le_max_left _ _
  have hb : (↑(z⁻¹) : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal ρ := by
    have hi : z⁻¹ ≤ r := inv_le_of_inv_le₀ hr (le_max_right _ _)
    refine (pow_le_pow_left' (ENNReal.coe_le_coe.mpr hi) 2).trans_eq ?_
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
    rfl
  refine ⟨z, hz, ?_⟩
  intro b Ω _ _ w e hB k x ht
  have ha := hh b e.law inferInstance e.start ((e.productBounded hz hB).mono hb) (k+1) x
  rw [e.readout] at ha
  refine le_trans (le_of_eq ?_) ha
  congr 5
  ext a
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.mul_succ, w.history_record _ _ ht]

end Gacs.Hybrid
