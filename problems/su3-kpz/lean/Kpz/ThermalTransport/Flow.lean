import Kpz.ThermalTransport.GNS

/-!
# Time evolution from the static Gibbs state

The commutator expands a local support by at most one site on each side.
Consequently its analytic series in the Gibbs norm converges on a uniform
interval, by the tracial estimate with a rescaling of time. The symmetric
analytic generator gives a strongly continuous unitary group on the
completed thermal space.
-/

noncomputable section

open Kpz.Setting
open scoped InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d}

theorem Supported.power {v : Loc d} {r : ℕ} (hv : Supported v r) (η : Bond d) (n : ℕ) :
    Supported ((η.Kloc^n) v) (r+n) := by
  have h := (η.Kloc_pow_eq (-(r:ℤ)-n) (2*r+1+2*n) n _ _ v hv le_rfl
    (by push_cast; omega)).2
  unfold Supported
  exact HL_mono (Rows.Iv_subset (by push_cast; omega) (by push_cast; omega)) h

namespace InvariantForm

variable (G : InvariantForm η)

/-- The local commutator has a common analytic radius in the thermal norm. -/
theorem analytic : AnalyticGen G.core G.K ((1 / (2*η.M)) / G.B) where
  pos := by have := η.M_pos; have := G.B_pos; positivity
  dense := G.dense
  symm := G.K_symmetric
  summ := by
    intro y t ht
    obtain ⟨v,rfl⟩ := G.embed.surjective_rangeRestrict y
    obtain ⟨r,hr⟩ := v.2
    have hB := G.B_pos
    have ht' : |t * G.B| < 1 / (2*η.M) := by
      rw [abs_mul,abs_of_pos hB]
      exact (lt_div_iff₀ hB).mp ht
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      ((η.analytic_Kloc.summ v _ ht').mul_left (G.C * G.B^r))
    intro n
    rw [G.K_pow]
    change |t|^n / (n.factorial:ℝ) * ‖G.embed ((η.Kloc^n) v)‖ ≤ _
    refine (mul_le_mul_of_nonneg_left
      (G.norm_embed _ (Supported.power hr η n)) (by positivity)).trans ?_
    rw [abs_mul,abs_of_pos hB,mul_pow,pow_add]
    change _ ≤ G.C * G.B^r * (_ * ‖(η.Kloc^n) v‖)
    exact le_of_eq (by ring)

def U : ℝ → G.H →L[ℂ] G.H := G.analytic.U

theorem group : Inputs.UGroup G.U where
  zero := G.analytic.U_zero
  add := G.analytic.U_add
  adj := G.analytic.adjoint_U
  cont := G.analytic.continuous_U

theorem deriv (v : Loc d) (t : ℝ) :
    HasDerivAt (fun s => G.U s (G.embed v))
      (G.U t (Complex.I • G.embed (η.Kloc v))) t := by
  have h := G.analytic.hasDerivAt_U (G.embed.rangeRestrict v) t
  rw [G.K_embed] at h
  exact h

theorem series (v : Loc d) {t : ℝ} (ht : |t| < (1 / (2*η.M) / G.B) / 2) :
    HasSum (fun n : ℕ => ec t n • G.embed ((η.Kloc^n) v)) (G.U t (G.embed v)) := by
  have h := G.analytic.U_hasSum (G.embed.rangeRestrict v) ht
  simp_rw [G.K_pow] at h
  exact h

theorem commute (x : ℤ) (t : ℝ) (v : G.H) : G.T x (G.U t v) = G.U t (G.T x v) := by
  refine G.analytic.intertwine G.analytic (G.T x).toContinuousLinearMap ?_ t v
  intro a b
  obtain ⟨u,rfl⟩ := G.embed.surjective_rangeRestrict a
  obtain ⟨w,rfl⟩ := G.embed.surjective_rangeRestrict b
  have he : translate x (η.Kloc w) = η.Kloc (translate x w) :=
    Subtype.ext (η.Kfun_Sh_loc w.2 x).symm
  rw [G.K_embed,G.K_embed]
  change ⟪G.embed (η.Kloc u),G.T x (G.embed w)⟫_ℂ =
    ⟪G.embed u,G.T x (G.embed (η.Kloc w))⟫_ℂ
  rw [G.T_embed,G.T_embed,he,G.inner_embed,G.inner_embed,G.symmetric]

end InvariantForm
end Kpz.ThermalTransport
