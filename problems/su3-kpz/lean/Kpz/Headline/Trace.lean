import Kpz.Headline.Wave
import Kpz.Experiment.FiniteChain

/-!
# The thermodynamic trace and the uniform bound on its Fourier transform

The correlation of finite open permutation chains has a unique thermodynamic
limit. For a traceless Hermitian probe, the cosine transform is bounded at
every scale by the static susceptibility normalization.
-/

noncomputable section
open Matrix Filter Real
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ}

lemma siteOp_eq {L : ℕ} (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    siteOp j o = Kpz.Lax.loc j o := rfl

lemma swapSites_eq {L : ℕ} (i j : Fin L) :
    (swapSites i j : Matrix (Config d L) (Config d L) ℂ) = Kpz.CurrentBound.Psw i j := rfl

lemma hamiltonian_eq (L : ℕ) : hamiltonian d L = Kpz.Rows.Finite.HI d L := rfl

lemma chargeAt_eq (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (x : ℤ) :
    chargeAt q N x = Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) x := by
  unfold chargeAt Kpz.Experiment.siteCharge
  by_cases h : -(N : ℤ) ≤ x ∧ x ≤ N
  · have h' : -(N : ℤ) ≤ x ∧ x < -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'), siteOp_eq]
    congr 1
    apply Fin.ext
    simp only
    omega
  · have h' : ¬ (-(N : ℤ) ≤ x ∧ x < -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

lemma correlation_eq [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (t : ℝ) (x : ℤ) :
    correlation q N t x =
      trace (Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) x *
        (Kpz.Experiment.spinUnitary d (2 * N + 1) t *
          Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) 0 *
          Kpz.Experiment.spinUnitary d (2 * N + 1) (-t))) /
        ((d : ℂ) ^ (2 * N + 1) * (Kpz.CurrentBound.chi q : ℂ)) := by
  unfold correlation evolve
  rw [chargeAt_eq, chargeAt_eq, hamiltonian_eq]
  rfl

variable {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}

/-- The thermodynamic correlation is obtained from open chains of length `2N+1`. -/
theorem thermodynamic_ct [NeZero d] (hh : qᴴ = q) :
    Thermodynamic q (Kpz.Setting.ct q) := by
  intro t x
  simp only [correlation_eq]
  exact Kpz.Experiment.tendsto_trace_swap_chain hh t x

/-- No scaling limit is needed for the uniform bound on the rescaled response. -/
theorem Thermodynamic.abs_rescaled_le_one (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (N k : ℝ) :
    |rescaled c N k| ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  exact (Kpz.Setting.swapBond d).abs_cosine_ct_le_one hh hn ht (k / N^2) (N^3)

/-- The limit is summable even with a quadratic spatial weight. -/
theorem Thermodynamic.summable (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (t : ℝ) :
    Summable fun x : ℤ => (1 + (x : ℝ)^2) * |c t x| := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  exact (Kpz.Setting.swapBond d).ct_summable ht t

/-- Conservation fixes the zero-momentum response at all times. -/
theorem Thermodynamic.total (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    ∑' x : ℤ, c t x = 1 := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  exact Kpz.Setting.Bond.ct_sum (Kpz.Setting.swap_conserves q) hh hn ht t

/-- Continuity holds jointly in unscaled momentum and physical time. -/
theorem Thermodynamic.continuous_cosine (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    Continuous fun p : ℝ × ℝ => ∑' x : ℤ, cos (p.1 * x) * c p.2 x := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  let η := Kpz.Setting.swapBond d
  have he := Kpz.Fibre.ev_mem_L0 ht
  refine (Complex.continuous_re.comp (η.continuous_phi he he.1)).congr fun p => ?_
  exact η.re_phi_ev hh hn ht p.1 p.2

end Kpz.Headline
