module

public import Quench.Protocol.RayCriterion

/-!
# A single fixed clock

A free interval at the end of the train cancels against free
evolution on the other path. We may therefore finish every
experiment at the same prescribed time. A zero preparing field
also reproduces the original Gibbs state in every trace, even
when a different basis was used at a degenerate eigenvalue.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ H : Type*} {l : Filter ι} {m n : ℕ}

theorem pulseControls_tail (a : Fin m → κ) (i : ℕ) (hi : 2*m < i) :
    pulseControls a i = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pulseControls,Function.update_of_ne (by omega : i ≠ 2*m+2),
      Function.update_of_ne (by omega : i ≠ 2*m+1)]
    exact ih _ (by omega)

theorem times_append (u : Angles n) (s : ℝ) :
    times (extendTimes (appendTime u s)) n = u := by
  have h := congrArg earlier (times_extend (appendTime u s))
  rw [earlier_appendTime] at h
  exact h

section

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ : Density H} {T : H →ₗ[ℂ] H}

omit [FiniteDimensional ℂ H] in
theorem State.Faithful.echo_trace (h : ρ.Faithful) (V : H ≃ₗᵢ[ℂ] H) :
    ρ.echo V = LinearMap.trace ℂ H (ρ.heat 1 * V.toLinearEquiv.toLinearMap) := by
  simpa only [State.mixedEcho_zero,ofReal_zero,sub_zero,State.heat_zero,mul_one] using
    (h.mixed_trace h V 0).symm

theorem zero_gibbs_echo (hρ : ρ.Faithful) (hT : T.IsSymmetric) (hz : T = 0)
    (V : H ≃ₗᵢ[ℂ] H) : (gibbs ρ hT).echo V = ρ.echo V := by
  subst T
  have ht : heatedEvolution ρ hT 1 = ρ.heat 1 := by
    simpa only [ofReal_one] using heatedEvolution_free ρ 1
  have hp : (gibbsRatio ρ hT:ℂ) = 1 := by
    rw [← heatedEvolution_trace,ht,hρ.trace_one]
  rw [heatedEvolution_one,hp,one_smul] at ht
  rw [(gibbs_faithful _ _).echo_trace,hρ.echo_trace,ht]

theorem evolve_control_congr (ρ : Density H) (hT : T.IsSymmetric) (hz : T = 0) (s : ℝ) :
    evolve (ρ.generator_symmetric T hT) s =
      evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) s := by
  subst T
  rfl

variable [Fintype κ] {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    {c : ℕ → κ → ℝ}

theorem echo_free_tail (ρ : Density H) (hc : c (n+1) = 0) (t : ℕ → ℝ) :
    echoUnitary ρ hX c t (n+1) = echoUnitary ρ hX c t n := by
  have he : field X (c (n+1)) = 0 := by simp [hc,field]
  let F := evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero)
  apply LinearIsometryEquiv.ext
  intro x
  apply (F (elapsed t (n+1))).injective
  simp only [F,echoUnitary,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rw [elapsed_succ,add_comm (elapsed t n),evolve_add,LinearIsometryEquiv.apply_symm_apply,
    trainUnitary,LinearIsometryEquiv.trans_apply,evolve_control_congr ρ (field_symmetric hX _) he]

theorem echo_append (ρ : Density H) (hc : c (n+1) = 0) (u : Angles n) (s : ℝ) :
    echoUnitary ρ hX c (extendTimes (appendTime u s)) (n+1) =
      echoUnitary ρ hX c (extendTimes u) n := by
  rw [echo_free_tail hX ρ hc,← echoUnitary_times,times_append]

end

variable [Fintype κ]

namespace Family

variable (A B : Family ι κ)

def clock (T : ℝ) (a : Fin m → κ) (i : ι) (u : Angles (2*m)) :=
  (A.ref i).echo (echoUnitary (A.ref i) (A.symmetry i) (pulseControls a)
    (extendTimes (appendTime u (T-∑ j, u j))) (2*m+1))

theorem clock_eq (T : ℝ) (a : Fin m → κ) (i : ι) (u : Angles (2*m)) :
    A.clock T a i u = A.echo (2*m) i (pulseControls a,u) := by
  simp only [clock,echo_append _ _ (pulseControls_tail a _ (Nat.lt_succ_self _)),echo,prep,
    pulseControls_initial]
  exact (zero_gibbs_echo (A.faithful i) _ (by simp [field]) _).symm

theorem clock_ray (T : ℝ) (a : Fin m → κ) (S : Arcs m) (i : ι) (s : ℝ) :
    A.clock T a i (fun j => s*S.lengths a j) = A.rays m a S i s := by
  rw [clock,echo_append _ _ (pulseControls_tail a _ (Nat.lt_succ_self _)),A.physical_ray]

theorem stable_clock [l.NeBot] (T : ℝ) (a : Fin m → κ) : Stable l (A.clock T a) := by
  have := l.nonempty_of_neBot
  have he : A.clock T a = fun i u => A.echo (2*m) i (pulseControls a,u) :=
    funext fun i => funext (A.clock_eq T a i)
  rw [he]
  exact (A.experiment (2*m)).fixed _

variable [l.NeBot] [l.IsCountablyGenerated]

theorem clocks_compare (hd : Words l (fun i => A.data i - B.data i))
    (T : ℝ) (a : Fin m → κ) :
    TendstoLocallyUniformly (fun i u => A.clock T a i u - B.clock T a i u) (fun _ => 0) l := by
  simp only [clock_eq]
  exact (A.echoes_compare B hd (2*m)).comp _ (continuous_const.prodMk continuous_id)

theorem clock_limits (h : WordLimits l A.data) (T : ℝ) (a : Fin m → κ) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly (A.clock T a) f l := by
  obtain ⟨f,hf,ht⟩ := A.echo_limits h (2*m)
  have he : A.clock T a = fun i u => A.echo (2*m) i (pulseControls a,u) :=
    funext fun i => funext (A.clock_eq T a i)
  rw [he]
  exact ⟨_,hf.comp (continuous_const.prodMk continuous_id),ht.comp _
    (continuous_const.prodMk continuous_id)⟩

end Family

end Quench.Protocol
end
