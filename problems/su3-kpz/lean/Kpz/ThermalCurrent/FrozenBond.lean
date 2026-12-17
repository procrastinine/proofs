import Kpz.ThermalCurrent.DefiningInvariant

/-!
# The zero coefficient and exact absence of transport

If an invariant bond satisfies the homogeneous test in one
nonzero direction, the joint commutant theorem makes it scalar.
Every finite-volume observable is then stationary. This separates
the zero-coefficient case from the thermal transport laws without
any limiting comparison of rates.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.Setting Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Singlet (evo evo_of_commute evo_zero_time)
open scoped Topology

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {k : Two d}
  {x y v : Fin N → ℝ} {z : ℂ} {σ : ℝ}

theorem scalar_of_zero_test (hi : Invariant V k) (hx : x ≠ 0) (hk : Test V k 0 (V.act x)) :
    ∃ z : ℂ, k = z • 1 := by
  apply hi.scalar_of_comm_oriented
  intro b
  have h := hk.all hi hx (Pi.single b 1)
  simpa only [Rep.act_single,Yangian.Test,oriented_apply,Complex.ofReal_zero,zero_smul] using h

variable [NeZero d] {η : Bond d} {q : One d}

theorem scalar_stationary (he : η.h = toCfg (z • 1)) (b : ℤ) (L : ℕ) (t : ℝ)
    (X : Matrix (Cfg d L) (Cfg d L) ℂ) : evo (η.HZ b L) t X = X := by
  apply evo_of_commute
  unfold Bond.HZ
  refine Commute.sum_left _ _ _ fun i _ => ?_
  unfold Bond.bondF
  split
  · have h₁ : toCfg (1 : Two d) = 1 :=
      map_one (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d))
    rw [he,toCfg_smul,h₁,map_smul,padL_one]
    exact (Commute.one_left _).smul_left _
  exact Commute.zero_left _

theorem scalar_no_transport (he : η.h = toCfg (z • 1)) (q : One d) (β : ℝ) :
    (∀ t x n, finiteSpin η β q t x n = finiteSpin η β q 0 x n) ∧
    (∀ t n, finiteTransfer η β q t n = 0) ∧
    (∀ p t, physicalMoment η β q p t = 0) ∧ ¬ThreeHalves η q β := by
  have hs (t : ℝ) (x : ℤ) : finiteSpin η β q t x = finiteSpin η β q 0 x := by
    funext n
    rw [finiteSpin,finiteSpin,chainH,scalar_stationary he,evo_zero_time]
  have hm (p t : ℝ) : physicalMoment η β q p t = 0 := by
    unfold physicalMoment
    simp_rw [hs t,sub_self,mul_zero]
    simp
  refine ⟨fun t x n => congrFun (hs t x) n,?_,hm,?_⟩
  · intro t n
    simp only [finiteTransfer,ThermalTransport.transferVariance,chainH,scalar_stationary he,sub_self,
      conjTranspose_zero,Matrix.zero_mul,gibbs_zero_matrix,Complex.zero_re]
  intro h
  have hp := h.2.2.1 1 one_pos (by norm_num)
  simp only [hm,Real.log_zero,zero_div] at hp
  have heq := tendsto_nhds_unique hp (tendsto_const_nhds (x := (0:ℝ)))
  norm_num at heq

/-- The homogeneous test excludes transport for every observable,
even one outside the span of the symmetry generators. -/
theorem zero_test_no_transport (he : η.h = toCfg k) (hi : Invariant V k)
    (hx : x ≠ 0) (hk : Test V k 0 (V.act x)) (q : One d) (β : ℝ) :
    (∀ t x n, finiteSpin η β q t x n = finiteSpin η β q 0 x n) ∧
    (∀ t n, finiteTransfer η β q t n = 0) ∧
    (∀ p t, physicalMoment η β q p t = 0) ∧ ¬ThreeHalves η q β := by
  obtain ⟨z,rfl⟩ := scalar_of_zero_test hi hx hk
  exact scalar_no_transport he q β

theorem defining_invariant_transport_iff {D : Rep G (Fin d)}
    (hd : 2 ≤ d) (hD : IsDefiningRep D)
    (he : η.h = toCfg k) (hi : Invariant D k)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves η q β ↔ ∀ z : ℂ, k ≠ z • 1 := by
  refine ⟨?_,fun h => defining_invariant_transport hd hD he hi h hh ht hn β⟩
  rintro h z rfl
  exact (scalar_no_transport he q β).2.2.2 h

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
  {F : LaxData S ι}

/-- For every bond solving the test, a nonzero coefficient is
necessary and sufficient once there is a reference family. -/
theorem ThermalFamily.transport_iff (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y))
    (he : η.h = toCfg k) (hi : Invariant S.V k) (hx : x ≠ 0)
    (hk : Test S.V k σ (S.V.act x)) (hv : S.V.act v ≠ 0) (β : ℝ) :
    ThreeHalves η (S.V.act v) β ↔ σ ≠ 0 := by
  refine ⟨fun h hz => ?_,fun hσ => hf.transport_of_test hy ht he hi hx hσ hk hv β⟩
  subst σ
  exact (zero_test_no_transport he hi hx hk _ _).2.2.2 h

end Kpz.ThermalCurrent
