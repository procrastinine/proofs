module

public import Quench.Protocol.ArcTrace

/-!
# Finite-system converse from a single switched strength

The pulse measurements use the original preparation and one
nonzero field per label. Agreement or convergence on the common
dilation windows is equivalent to the corresponding assertion
for all separated equilibrium words. Window sizes may be chosen
separately for each ordered pulse experiment.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ : Type*} [Fintype κ] {l : Filter ι} {L : ℝ} {m : ℕ}

namespace Family

variable (A B : Family ι κ)

def rays : PulseFamily ι κ := fun _ a S i z =>
  fractionalTrace (A.ref i) (A.ref i) (A.symmetry i) (pulseControls a) 1
    (scaled (S.lengths a) z)

theorem physical_ray (a : Fin m → κ) (S : Arcs m) (i : ι) (s : ℝ) :
    A.rays m a S i s =
      (A.ref i).echo (echoUnitary (A.ref i) (A.symmetry i) (pulseControls a)
        (extendTimes (fun j => s * S.lengths a j)) (2*m)) :=
  original_real (A.symmetry i) (A.faithful i) _ _ _

theorem pulseRays : PulseRays l A.data A.rays := by
  intro n a S
  have ht := S.terminal a
  let D := 2 - ∑ j, S.lengths a j
  have hd : 1 < D := by unfold D; linarith [ht.margin]
  refine ⟨D,hd,ray_tube (one_pos.trans hd) ?_ ?_,fun s hs i =>
    arcs_expansion (A.symmetry i) (A.faithful i) S a hs.1 hs.2.le⟩
  · intro i
    exact fractionalTrace_entire (A.symmetry i) (pulseControls a) (A.ref i) (A.ref i) 1
      (scaled (S.lengths a)) (fun _ => by unfold scaled; fun_prop)
  obtain ⟨M,hM,h⟩ := A.ratio_bound (pulseControls a) (2*n)
  refine ⟨Real.exp M,Real.exp_pos _,.of_forall fun i z hz => ?_⟩
  exact fractionalTrace_bound (A.symmetry i) _ (A.faithful i) (A.faithful i) hM le_rfl
    (scaled_budget (S.segments a).nonnegative ht.dilated.le hz) (h i)

theorem stableRays : StableRays l A.rays := by
  intro n a S
  unfold realRay
  simp only [physical_ray]
  have ht : Continuous (fun s : ℝ => extendTimes (fun j => s * S.lengths a j)) :=
    (continuous_extendTimes (2*n)).comp (show Continuous
      (fun (s : ℝ) (j : Fin (2*n)) => s*S.lengths a j) by fun_prop)
  refine stable_echo (Y := ℝ) (H := A.space) (ρ := A.ref) (X := A.marks)
    (c := fun _ => pulseControls a) (σ := fun i _ => A.ref i)
    (K := fun _ => fieldScale κ (A.C*4^A.b) A.b 1) (b := A.b) (l := l)
    A.symmetry continuous_const ht _ (.of_forall fun i => (A.cap i).sources) ?_
  refine .of_forall fun i _ => ⟨1,?_⟩
  rw [pulseControls_initial]
  exact original_shift (A.faithful i)

variable [l.NeBot] [l.IsCountablyGenerated]

theorem window_iff (hl : 0 < L) :
    PulseWindow l (A.rays-B.rays) L ↔ Words l (fun i => A.data i - B.data i) := by
  have := l.nonempty_of_neBot
  exact A.pulseRays.comparison B.pulseRays A.domination B.domination A.stable B.stable
    A.stableRays B.stableRays hl

theorem limits_iff (hl : 0 < L) :
    PulseLimits l A.rays L ↔ WordLimits l A.data := by
  have := l.nonempty_of_neBot
  exact A.pulseRays.limits_iff A.domination A.stable A.stableRays hl

theorem word_from_arcs (a : Fin m → κ)
    (h : ∀ S : Arcs m, ∃ L > 0, Short l ((A.rays-B.rays) m a S) L)
    {x : Angles m} (hx : Ordered x) :
    Tendsto (fun i => A.data i m a x - B.data i m a x) l (𝓝 0) := by
  have := l.nonempty_of_neBot
  exact (A.pulseRays.sub B.pulseRays A.domination B.domination).word
    (A.domination.sub B.domination) ((A.stable.sub B.stable) m a) h hx

theorem word_limit_from_arcs (a : Fin m → κ)
    (h : ∀ S : Arcs m, ∃ L > 0, ∀ t ∈ Ioo (0:ℝ) L, HasLimit l (fun i => A.rays m a S i t))
    {x : Angles m} (hx : Ordered x) : HasLimit l (fun i => A.data i m a x) := by
  have := l.nonempty_of_neBot
  apply hasLimit_iff.mpr
  refine (A.pulseRays.pairs A.domination).word A.domination.pairs
    (A.stable.pairs m a) (fun S => ?_) hx
  obtain ⟨L,hL,ht⟩ := h S
  exact ⟨L,hL,fun t h' => hasLimit_iff.mp (ht t h')⟩

end Family

end Quench.Protocol
end
