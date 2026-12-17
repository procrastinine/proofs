import Kpz.ThermalTransport.Flux

/-!
# A static row identity determines the time derivative at the cut

Conservation of the auxiliary plus physical charge identifies the
spatial difference of the swept auxiliary spin. The integrated
continuity equation then fixes its time evolution up to a vector
invariant under spatial shifts. In the centered thermal space that
vector is zero by clustering.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Equilibrium.injective_difference (E : Equilibrium H) :
    Function.Injective (fun v => E.T (-1) v - v) := by
  intro v w hv
  have h : E.T (-1) (v-w) = v-w := by
    rw [map_sub]
    change E.T (-1) v - v = E.T (-1) w - w at hv
    calc
      _ = (E.T (-1) v - v) - (E.T (-1) w - w) + (v-w) := by abel
      _ = _ := by rw [hv,sub_self,zero_add]
  have h₁ : E.T 1 (v-w) = v-w := by
    calc
      _ = E.T 1 (E.T (-1) (v-w)) := by rw [h]
      _ = _ := by rw [E.add,add_neg_cancel,E.zero]
  have ht (n : ℕ) : E.T n (v-w) = v-w := by
    induction n with
    | zero => simpa using E.zero (v-w)
    | succ n ih => rw [Nat.cast_succ,← E.add,h₁,ih]
  have hc := E.cluster (v-w) (v-w)
  simp_rw [ht] at hc
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp
    (tendsto_nhds_unique tendsto_const_nhds hc))

namespace Charge

variable {E : Equilibrium H} (A : Charge E)
    {M : H →L[ℂ] H} {b : H}

theorem transfer_gradient (hm : ∀ n v, E.T n (M v) = M (E.T n v))
    (hu : ∀ t, M * E.U t = E.U t * M)
    (hq : M A.q = A.q + E.T (-1) b - b) (t : ℝ) :
    E.U t b - b = M (A.dynamics.transfer t) - A.dynamics.transfer t := by
  have h := A.dynamics.integrated_equation t
  change E.U t A.q - E.U 0 A.q =
    E.T (-1) (A.dynamics.transfer t) - A.dynamics.transfer t at h
  rw [E.time_zero] at h
  have hM := congrArg M h
  have ht : M (E.U t A.q) = E.U t (M A.q) := DFunLike.congr_fun (hu t) _
  rw [map_sub,map_sub,ht,hq,map_sub,map_add,← E.commute,← hm] at hM
  apply E.injective_difference
  dsimp only
  rw [map_sub,map_sub]
  have he := congrArg₂ (fun a b : H => a - b) hM h
  calc
    _ = (E.U t A.q + E.T (-1) (E.U t b) - E.U t b - (A.q + E.T (-1) b - b)) -
        (E.U t A.q - A.q) := by abel
    _ = _ := by rw [he]; abel

theorem cut_flux (hm : ∀ n v, E.T n (M v) = M (E.T n v))
    (hu : ∀ t, M * E.U t = E.U t * M)
    (hq : M A.q = A.q + E.T (-1) b - b) (t : ℝ) :
    HasDerivAt (fun s => E.U s b) (E.U t (M A.j - A.j)) t := by
  have hc := A.dynamics.continuous
  have hd : HasDerivAt A.dynamics.transfer (E.U t A.j) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : (fun s => E.U s b) = fun s => M (A.dynamics.transfer s) - A.dynamics.transfer s + b :=
    funext fun s => sub_eq_iff_eq_add.mp (A.transfer_gradient hm hu hq s)
  have ht : M (E.U t A.j) = E.U t (M A.j) := DFunLike.congr_fun (hu t) _
  rw [he,map_sub,← ht]
  exact (((M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd).sub hd).add_const b

end Charge

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

namespace GibbsLimit

/-- The normalization of the swept auxiliary generator is the same as
that of the current. -/
def cutOfGradient (G : GibbsLimit η β) (q : One d) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (M : G.form.H →L[ℂ] G.form.H) (b : G.form.H)
    (hM : ‖M‖ ≤ 1) (hm : ∀ n v, G.form.T n (M v) = M (G.form.T n v))
    (hu : ∀ t, M * G.form.U t = G.form.U t * M)
    (hq : M (G.form.embed (spinDensity q)) =
      G.form.embed (spinDensity q) + G.form.T (-1) b - b) :
    G.PhysicalCut q where
  T := M
  b := (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) • b
  contraction := hM
  commute := hu
  spatial := hm
  flux t := by
    have h := (G.charge q hc hp).cut_flux (b := b) (M := M) hm hu hq t
    simp only [normalizedCurrent,map_smul,← smul_sub]
    exact h.const_smul (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ)

end GibbsLimit
end Kpz.ThermalTransport
