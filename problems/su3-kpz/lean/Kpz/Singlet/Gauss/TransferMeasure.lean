import Kpz.Singlet.Gauss.TransferInfinite
import Kpz.Singlet.Gauss.GaussProfile
import Kpz.Experiment.MeasurementSpectrum

/-!
# Two projective measurements of the charge in the singlet-projector chain

`transferLaw J X L n t` is the law of the difference of the two outcomes when the charge `Σ_{i<n} X_i` of the first
`n` sites of an open chain of `L` sites is measured in the maximally mixed state, the chain evolves with
`e^{-itH}`, `H = Σ |s⟩⟨s|`, and the charge is measured again. For a Noether charge `X` it is the law of the
transferred charge of the Temperley–Lieb chain (`transferLaw_eq_cutLaw`), hence the limit theorems of
`TransferInfinite` apply to it: `singlet_transfer_law` contains the law on the infinite chain, its scaling limit
and the scaling limit on long open chains.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.TraceState Matrix

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d : ℕ}

/-- The charge of the first `n` sites of the chain of `L` sites. -/
def partCharge (X : Matrix (Fin d) (Fin d) ℂ) (L n : ℕ) : Op d L :=
  ∑ i : Fin L, if i.val < n then siteOp i X else 0

lemma partCharge_isHermitian {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = X) (L n : ℕ) :
    (partCharge X L n).IsHermitian := by
  unfold partCharge
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [siteOp_conjTranspose, hX]
  · exact conjTranspose_zero

lemma hamiltonian_conjTranspose [NeZero d] (J : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) : (hamiltonian J L)ᴴ = hamiltonian J L := by
  unfold hamiltonian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact singletBond_conjTranspose _ _ _
  · exact conjTranspose_zero

section Law

variable [NeZero d]

/-- **The two-measurement law of the singlet-projector chain.** -/
def transferLaw {J X : Matrix (Fin d) (Fin d) ℂ} (h : IsCharge J X) (L n : ℕ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Experiment.chargeLaw (partCharge_isHermitian h.herm L n) (expI (hamiltonian J L) (-t)),
    Experiment.chargeLaw_prob _ (expI_unitary_left (hamiltonian_conjTranspose J L) _)⟩

omit [NeZero d] in
private lemma trace_conj4 {G A B C D : Op d L} (hG : Gᴴ * G = 1) :
    trace (G * A * Gᴴ * (G * B * Gᴴ) * (G * C * Gᴴ) * (G * D * Gᴴ)) = trace (A * B * C * D) := by
  have e : G * A * Gᴴ * (G * B * Gᴴ) * (G * C * Gᴴ) * (G * D * Gᴴ) = G * (A * B * C * D) * Gᴴ := by
    calc _ = G * A * (Gᴴ * G) * B * (Gᴴ * G) * C * (Gᴴ * G) * D * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hG]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hG, Matrix.mul_one]

/-- The two-measurement law is the law of the transferred charge of the Temperley–Lieb chain. -/
theorem transferLaw_eq_cutLaw {J X : Matrix (Fin d) (Fin d) ℂ} (h : IsCharge J X) :
    ∃ q : Fin d → ℝ, ∑ a, q a = 0 ∧ chi q = susceptibility X ∧
      ∀ (L n : ℕ) (t : ℝ), n ≤ L → transferLaw h L n t = cutLaw q L n t := by
  have hJ1 : J * Jᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 h.unitary
    rwa [star_eq_conjTranspose] at this
  obtain ⟨W, q, hW1, hD, hsumq, hchi⟩ := exists_charge_spectrum h.unitary h.herm h.skew
  refine ⟨q, hsumq, hchi, fun L n t hn => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Op d L, G = gaugeG J W L := ⟨_, rfl⟩
  have hG1 : G * Gᴴ = 1 := by rw [hG]; exact gaugeG_unitary hJ1 hW1 _
  have hG2 : Gᴴ * G = 1 := mul_eq_one_comm.1 hG1
  have hHam : G * hamiltonian J L * Gᴴ = tlH d L := by rw [hG]; exact gauge_hamiltonian hJ1 hW1
  have hQ : G * partCharge X L n * Gᴴ = diagonal fun w => ((altSum q (stk w n) : ℝ) : ℂ) := by
    rw [hG, ← stagCharge_eq_diagonal q hn]; exact gauge_charge hJ1 hW1 h.skew hD n
  refine Subtype.ext (Measure.ext_of_charFun (μ := (transferLaw h L n t : Measure ℝ))
    (ν := (cutLaw q L n t : Measure ℝ)) (funext fun u => ?_))
  -- the exponentials in the gauge of the Temperley–Lieb chain
  have hU : ∀ s, G * expI (hamiltonian J L) s * Gᴴ = expI (tlH d L) s := fun s => by
    rw [← conj_expI_unitary hG1 hG2, hHam]
  have hR : ∀ z : ℝ, G * NormedSpace.exp (((z : ℂ) * Complex.I) • partCharge X L n) * Gᴴ =
      dexp fun w => z * altSum q (stk w n) := fun z => by
    have e1 : ((z : ℂ) * Complex.I) • partCharge X L n = z • (Complex.I • partCharge X L n) := by
      rw [mul_smul, Complex.coe_smul]
    rw [e1]
    change G * expI (partCharge X L n) z * Gᴴ = _
    rw [← conj_expI_unitary hG1 hG2, hQ]
    exact expI_dg (fun w => altSum q (stk w n)) z
  have hchar := Experiment.chargeLaw_charFun (partCharge_isHermitian h.herm L n) (expI (hamiltonian J L) (-t)) u
  have hcard : (Fintype.card (Config d L) : ℂ) = (d : ℂ) ^ L := by simp
  have hadj : (expI (hamiltonian J L) (-t))ᴴ = expI (hamiltonian J L) t := by
    rw [expI_conjTranspose (hamiltonian_conjTranspose J L), neg_neg]
  have hneg : (-((u : ℂ) * Complex.I)) • partCharge X L n = (((-u : ℝ) : ℂ) * Complex.I) • partCharge X L n := by
    push_cast; rw [neg_mul]
  rw [hcard, hadj, hneg, ← trace_conj4 hG2, hR, hR, hU, hU] at hchar
  have hE := pairE_eq_tau (fun w : Config d L => -u * altSum q (stk w n)) tlH_conjTranspose t
  rw [conj_expI] at hE
  have e2 : (fun w : Config d L => -(-u * altSum q (stk w n))) = fun w => u * altSum q (stk w n) := by
    funext w; ring
  rw [e2, TraceState.tau] at hE
  refine hchar.trans ?_
  rw [← charFun_cutLaw_neg, cutLaw, ProbabilityMeasure.coe_mk, charFun_pairLaw, pairC, ← hE]
  refine congrArg (· / (d : ℂ) ^ L) (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_)
  refine congrArg (fun x => (tw (tlH d L) t w w' : ℂ) * Complex.exp x) ?_
  unfold cutDiff
  push_cast; ring

/-- **The law of the charge transfer in the singlet-projector chains** (cor:transfer-law, cor:transfer-law-infinite).
Let `d ≥ 3`, `J` unitary and `X ≠ 0` a Noether charge. At every time the two-measurement laws of open chains converge
weakly when both parts of the chain grow, to a law `ν t` that does not depend on the lengths. As `t → ∞`, the law
`ν t` divided by `√χ t^{1/4}` converges weakly to the law of `(2𝒟)^{1/4} √|G₁| G₂` with independent standard
Gaussians, and all absolute moments converge. The same holds for the two-measurement laws of open chains whose
parts have at least `transferRate d * t + 1` sites. -/
theorem singlet_transfer_law (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (h : IsCharge J X) :
    ∃ ν : ℝ → ProbabilityMeasure ℝ,
      (∀ (t : ℝ) (L n : ℕ → ℕ), Tendsto n atTop atTop → Tendsto (fun j => L j - n j) atTop atTop →
        Tendsto (fun j => transferLaw h (L j) (n j) t) atTop (𝓝 (ν t))) ∧
      TransferScaling hd (susceptibility X) ν ∧
      ∀ L n : ℝ → ℕ, (∀ᶠ t in atTop, transferRate d * t + 1 ≤ n t) →
        (∀ᶠ t in atTop, transferRate d * t + 1 + n t ≤ L t) →
        TransferScaling hd (susceptibility X) fun t => transferLaw h (L t) (n t) t := by
  obtain ⟨q, hq, hχ, hlaw⟩ := transferLaw_eq_cutLaw h
  have hχ0 : 0 < chi q := by rw [hχ]; exact CurrentBound.chi_pos h.herm h.ne_zero
  refine ⟨transferLim q, fun t L n hn hL => ?_, ?_, fun L n hn hL => ?_⟩
  · refine (tendsto_cutLaw q t hn hL).congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with j hj
    exact (hlaw _ _ t (by omega)).symm
  · rw [← hχ]; exact tendsto_transferLim hd hq hχ0
  · rw [← hχ]
    refine (tendsto_open_transfer hd hq hχ0 hn hL).congr ?_
    filter_upwards [hL, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    refine (hlaw _ _ t ?_).symm
    have hr := transferRate_pos (d := d)
    have : (n t : ℝ) ≤ L t := by nlinarith
    exact_mod_cast this

end Law

end Kpz.Singlet
