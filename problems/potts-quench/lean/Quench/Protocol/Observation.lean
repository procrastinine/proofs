module

public import Quench.Protocol.Family

/-!
# Finite-strength echoes and observations from thermal words

Each detector uses a train followed by a short insertion and the
inverse train. The endpoint estimate for that echo controls the
error of extracting the expectation. All strengths, the preparing
field and the signed durations vary jointly in these limits.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ H : Type*} [Fintype κ] {l : Filter ι}

abbrev Settings (κ : Type*) (n : ℕ) := (ℕ → κ → ℝ) × (Fin n → ℝ)

def detectorSettings (n : ℕ) (a : κ → ℝ) (y : Settings κ n) (s : ℝ) :
    Settings κ (n+2+n) :=
  (detectorControls n y.1 a,times (detectorTimes n (extendTimes y.2) s) (n+2+n))

theorem echoUnitary_times [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : Density H) {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    echoUnitary ρ hX c (extendTimes (times t n)) n = echoUnitary ρ hX c t n := by
  have he : trainUnitary ρ hX c (extendTimes (times t n)) n = trainUnitary ρ hX c t n := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [← pulseProduct_real,← pulseProduct_real,times_extend]
  rw [echoUnitary,echoUnitary,he,← elapsed_times,times_extend,elapsed_times]

namespace Family

variable (A B : Family ι κ)

def observation (n : ℕ) (a : κ → ℝ) (i : ι) (y : Settings κ n) :=
  detector (field (A.marks i) a)
    (train (A.ref i) (A.symmetry i) y.1 (extendTimes y.2) (A.prep i (y.1 0)).purify n)

theorem echo_times (n : ℕ) (i : ι) (c : ℕ → κ → ℝ) (t : ℕ → ℝ) :
    A.echo n i (c,times t n) =
    trainEcho (A.ref i) (A.symmetry i) c t (A.prep i (c 0)).purify n := by
  simp only [echo,echoUnitary_times,trainEcho_eq]

theorem echo_detector (n : ℕ) (a : κ → ℝ) (i : ι) (y : Settings κ n) (s : ℝ) :
    A.echo (n+2+n) i (detectorSettings n a y s) =
      detectorEcho (A.ref i) (field_symmetric (A.symmetry i) a)
        (train (A.ref i) (A.symmetry i) y.1 (extendTimes y.2) (A.prep i (y.1 0)).purify n) s := by
  rw [detectorSettings,A.echo_times,detectorControls_initial,detector_schedule]

theorem probe [l.NeBot] (n : ℕ) (a : κ → ℝ) :
    Probe l (fun i y s => A.echo (n+2+n) i (detectorSettings n a y s)) (A.observation n a) := by
  simp only [echo_detector]
  exact finite_probe (Y := Settings κ n) (H := A.space) (ρ := A.ref) (X := A.marks)
    (c := Prod.fst) (t := fun y => extendTimes y.2)
    (K := fun _ => fieldScale κ (A.C*4^A.b) A.b 1) (b := A.b) (l := l)
    A.symmetry (σ := fun i y => A.prep i (y.1 0))
    continuous_fst ((continuous_extendTimes n).comp continuous_snd) n
    (.of_forall fun i => (A.cap i).sources) (.of_forall fun i y => ⟨_,A.shift (y.1 0) i⟩) a

variable [l.IsCountablyGenerated] [l.NeBot]

theorem echoes_compare (hd : Words l (fun i => A.data i - B.data i)) (n : ℕ) :
    TendstoLocallyUniformly (fun i y => A.echo n i y - B.echo n i y) (fun _ => 0) l := by
  have := l.nonempty_of_neBot
  exact (A.experiment n).compare (B.experiment n) A.domination B.domination hd

theorem observations_compare (hd : Words l (fun i => A.data i - B.data i)) (n : ℕ)
    (a : κ → ℝ) :
    TendstoLocallyUniformly (fun i y => A.observation n a i y - B.observation n a i y)
      (fun _ => 0) l := by
  have := l.nonempty_of_neBot
  exact (A.experiment (n+2+n)).detectors (test := detectorSettings n a) (B.experiment (n+2+n))
    A.domination B.domination hd (A.probe n a) (B.probe n a)

theorem echo_limits (h : WordLimits l A.data) (n : ℕ) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly (A.echo n) f l := by
  have := l.nonempty_of_neBot
  exact (A.experiment n).limits A.domination h

theorem observation_limits (h : WordLimits l A.data) (n : ℕ) (a : κ → ℝ) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly (A.observation n a) f l := by
  have := l.nonempty_of_neBot
  exact (A.experiment (n+2+n)).detector_limits (test := detectorSettings n a)
    A.domination h (A.probe n a)

end Family

end Quench.Protocol
end
