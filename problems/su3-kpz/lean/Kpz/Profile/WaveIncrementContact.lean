import Kpz.Profile.WaveContactBoundary
import Kpz.Profile.WaveContactMatrix
import Kpz.Profile.WaveIncrementDensity
import Kpz.Profile.WaveIncrementScale

/-!
# Real increments from the inverse moment

The contact bound on a pair of auxiliary matrices controls the
distance between their cut vectors. Subtracting the one-site
prediction then gives a bound on each momentum fibre. Neither
step requires an upper bound on the momentum.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace Contact

open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} (L : Kpz.LaxFamily.Setting n d) (hL : IsDefiningSU L)
    {ι β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype β] [DecidableEq β] [Nonempty β] {a s t : ℕ}
    (R : RectangleModule ι d a s) (S : RectangleModule β d a t)
    (ha₀ : 1 ≤ a) (ha : a < d)


lemma predicted_cut (hh : q.IsHermitian) (htr : trace q = 0) (hs : 1 ≤ s) (u : ℝ) :
    Predicted (Increment.weight a s u) (Innovation.cut R L hL ha₀ ha q u) := by
  have he : Increment.weight a s u = u^2 + halfWidth a s^2 := rfl
  rw [he]
  refine ⟨by nlinarith [width_ge_one ha₀ hs,sq_nonneg u],
    Innovation.left R L hL ha₀ ha q u,fun x hx => ?_⟩
  rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  exact Innovation.predict R L hL ha₀ ha hs hh htr u x hx

include L hL in
theorem distance (hh : q.IsHermitian) (htr : trace q = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        [Fintype β] [DecidableEq β] [Nonempty β] (a s t : ℕ)
        (R : RectangleModule ι d a s) (S : RectangleModule β d a t)
        (ha₀ : 1 ≤ a) (ha : a < d) (_hs : 1 ≤ s) (_ht : s ≤ t) (_ht' : t ≤ s+1)
        (u v : ℝ),
      ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL ha₀ ha q v‖^2 ≤
        B*log (2*s)*((t:ℝ)-s+|u-v|)^2 := by
  obtain ⟨B,hB,h⟩ := matrix_bound q htr
  refine ⟨B,hB,?_⟩
  intro ι β _ _ _ _ _ _ a s t R S ha₀ ha hs ht ht' u v
  obtain ⟨U,he⟩ := (R.evaluation ha.le).exists_exchange (S.evaluation ha.le) u v
  rw [cut_exact L hL R S ha₀ ha hh htr he]
  exact h ι β a s t R S ha₀ ha hs ht ht' u v U he

variable [IsMarkovKernel κ] {D : ChargeSpectrum q κ} {B : ℝ}
    {F G : ℝ × Ω → ℂ}

def constant (q : Matrix (Fin d) (Fin d) ℂ) (B : ℝ) :=
  (24*π*B+144*π*(2*|(trace (q*q)).re|))*(2*((d:ℝ)+2))^2

omit [NeZero d] in
lemma constant_pos (q : Matrix (Fin d) (Fin d) ℂ) (hB : 0 < B) :
    0 < constant q B := by unfold constant; positivity

theorem row_difference (hh : q.IsHermitian) (htr : trace q = 0)
    (hs : 1 ≤ s) (ht : s ≤ t) (ht' : t ≤ s+1) (u v : ℝ)
    (he : ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL ha₀ ha q v‖^2 ≤
      B*log (2*s)*((t:ℝ)-s+|u-v|)^2)
    (hx : (R.realGate L hL ha.le ha₀ u).Trow (qv q 0) ∈ D.space)
    (hy : (S.realGate L hL ha.le ha₀ v).Trow (qv q 0) ∈ D.space)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient
      ((R.realGate L hL ha.le ha₀ u).Trow (qv q 0)) p = F p)
    (hg : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient
      ((S.realGate L hL ha.le ha₀ v).Trow (qv q 0)) p = G p) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖F (k,z)-G (k,z)‖^2) (κ k) ∧
      (∫ z, ‖F (k,z)-G (k,z)‖^2 ∂κ k) ≤
        constant q B*Dk k^2*((s:ℝ)+|u|+|v|)^2*log (2*s)*((t:ℝ)-s+|u-v|)^2 := by
  let X := Innovation.cut R L hL ha₀ ha q u
  let Y := Innovation.cut S L hL ha₀ ha q v
  have hc : X ∈ H0 := bn_centered _ (R.trace_action_zero ha.le htr) _
  have hc' : Y ∈ H0 := bn_centered _ (S.trace_action_zero ha.le htr) _
  have h₁ : qv q 0 - (R.realGate L hL ha.le ha₀ u).Trow (qv q 0) = X - Sh (-1) X :=
    gate_gradient _ (Innovation.charge R L hL ha₀ ha hh htr u).comm
  have h₂ : qv q 0 - (S.realGate L hL ha.le ha₀ v).Trow (qv q 0) = Y - Sh (-1) Y :=
    gate_gradient _ (Innovation.charge S L hL ha₀ ha hh htr v).comm
  have h₃ : (S.realGate L hL ha.le ha₀ v).Trow (qv q 0) -
      (R.realGate L hL ha.le ha₀ u).Trow (qv q 0) = (X-Y) - Sh (-1) (X-Y) := by
    rw [map_sub,sub_sub_sub_comm,← h₁,← h₂]
    abel
  have hd := ChargeSpectrum.gradient_density hx hy (Submodule.sub_mem _ hc hc') h₃ hf hg
  have h₄ := ChargeSpectrum.predicted_density (ChargeSpectrum.gradient_mem hx D.charge hc h₁)
    (ChargeSpectrum.gradient_mem hy D.charge hc' h₂)
    (predicted_cut L hL R ha₀ ha hh htr hs u)
    (predicted_cut L hL S ha₀ ha hh htr (hs.trans ht) v)
    (cut_variance L hL S ha₀ ha hh htr (hs.trans ht) v)
  have h₅ := Increment.density_scale (by exact_mod_cast hs : (1:ℝ) ≤ s)
    (by exact_mod_cast ht : (s:ℝ) ≤ t) (by exact_mod_cast ht' : (t:ℝ) ≤ s+1)
    (Nat.cast_nonneg a) (by exact_mod_cast ha.le : (a:ℝ) ≤ d)
    (by positivity : 0 ≤ 2*|(trace (q*q)).re|) (sq_nonneg _) he
  filter_upwards [hd,h₄] with k hk hk'
  simp_rw [norm_sub_rev (F _) (G _)]
  exact ⟨hk.1,hk.2.trans_le ((mul_le_mul_of_nonneg_left (hk'.trans h₅) (sq_nonneg _)).trans_eq
    (by unfold constant; ring))⟩

end Contact
end Kpz.Profile.Cut
