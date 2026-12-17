import Kpz.ThermalTransport.LocalSeed

/-!
# The cut from a single free-interval estimate

Once the nonscalar register errors are summable on free intervals, the
two required approximations follow for every fixed physical input and
every register charge. The thermal row and its cut then follow from
the train relation and the charge conservation identity.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

namespace Fresh

variable (h : Fresh η β R)
include h

theorem local_approximation {r : ℕ} (A : Joint α d (2*r+1))
    {W : ∀ n : ℕ, Joint α d (edges n+1)} {v : ℕ → Loc d}
    (hW : ∀ᶠ n in atTop, W n = extendLeft R (edges n+1) (n+1-r) A)
    (hv : ∀ k, projection R r A k = v (k+r)) :
    LocalApproximation η β W v := by
  intro ε hε
  have ht := (h.tail_limit A).pow 2
  rw [zero_pow (by norm_num : 2 ≠ 0)] at ht
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (K+r)] with m hm
  filter_upwards [eventually_ge_atTop m,hW] with n hn hw
  let k := m-r
  have hkr : k+r=m := by unfold k; omega
  have hk := hv k
  rw [hkr] at hk
  rw [← thermal_sq,← hk,projection_eq R A (by omega),hw]
  refine (pow_le_pow_left₀ (thermal_nonneg _ _ _)
    (h.stage_approximation A (by unfold edges; omega) (by omega)) _).trans ?_
  exact le_of_lt (hK k (by unfold k; omega))

theorem buffered : Buffered η β R := by
  intro v
  obtain ⟨r,hr⟩ := v.2
  refine h.local_approximation (physicalSeed R r v) ?_ (projection_physical R hr)
  filter_upwards [eventually_ge_atTop r] with n hn
  exact full_physical R hr (by omega)

theorem register (Q : Matrix α α ℂ) :
    LocalApproximation η β (fullRegister R Q) (finiteRegister R Q) :=
  h.local_approximation (r := 0) (chargeSeed R Q)
    (Eventually.of_forall (full_register R Q)) (projection_register R Q)

/-- The thermal cut for a charge-conserving unitary train. -/
theorem physicalCut (T : Train η R) (G : GibbsLimit η β)
    {Q : Matrix α α ℂ} {q : One d} (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) :
    ∃ C : G.PhysicalCut q, (∀ x, ‖C.T x‖ = ‖x‖) ∧
      (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop (𝓝 (C.T (G.form.embed a)))) ∧
      Tendsto (fun n => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
        G.form.embed (finiteRegister R Q n)) atTop (𝓝 C.b) :=
  h.buffered.physicalCut T G hc hp hg (h.register Q)

end Fresh
end Kpz.ThermalTransport
