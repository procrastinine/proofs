import Kpz.ThermalCurrent.VertexQuadraticStationary
import Kpz.ThermalCurrent.VertexQuadraticBound

/-!
# A stationary state for a quadratic row at finite temperature

For a physical Hamiltonian passing the two-site test and a quadratic
unitary row, the renewal channel at sufficiently large rapidity has a
faithful stationary state. The constants are uniform in the auxiliary
dimension and in the width parameter.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}

variable [Nonempty α] {E : Bool → PairM α (Fin d)} {S : Scale (Z η β)}

lemma stationary_average {R : Gate α d} (ht : stationary η β R S ρ) (X : Mat α) :
    HasSum (fun n => (law η β S).physicalWeight n *
      mean ρ (action η β R (n-1) X)) (mean ρ X) := by
  have hm (X : Mat α) : mean ρ X = (Fintype.card α:ℝ) * evaluate ρ X := by
    unfold evaluate mean
    rw [ntr,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
      mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have hw : HasSum (fun j => (law η β S).w j * mean ρ (action η β R j X)) (mean ρ X) := by
    simp_rw [hm,mul_left_comm ((law η β S).w _) (Fintype.card α:ℝ)]
    exact (ht X).mul_left _
  simpa only [sum_range_one,Law.physicalWeight,zero_mul,add_zero] using
    (hasSum_nat_add_iff (f := fun n : ℕ =>
      (law η β S).physicalWeight n * mean ρ (action η β R (n-1) X)) (g:=mean ρ X) 1).mp hw

omit [NeZero d] in
lemma identifies {p : ℕ} [NeZero p] {η : Bond p} {S : Scale (Z η β)}
    {P : Quadratic V α s h} (W : P.Register p u) (ht : stationary η β W.R S ρ)
    (hf : Faithful ρ) (hc : ∀ i, η.Conserves (W.U i)) :
    W.Equilibrium η β (law η β S) ρ :=
  ⟨hf,hc,stationary_average ht⟩

lemma threshold {A : ℝ} (ha : 0 < A) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, 0 ≤ x → x ≤ t → A*x^2 ≤ 1/8 := by
  refine ⟨(8*(1+A))⁻¹,by positivity,fun x hx hx' => ?_⟩
  rw [← one_div,le_div_iff₀ (by positivity)] at hx'
  have hx1 : x ≤ 1 := by nlinarith
  nlinarith [mul_nonneg ha.le (show 0 ≤ x - x^2 by nlinarith)]

end Endpoint

open Endpoint Kpz.ThermalRegister.Response

variable {H : Two d} {σ : ℝ} {y : Fin N → ℝ}

/-- The ordinary renewal law has a normalized stationary density.
In addition to two-sided order bounds, all two-letter derivatives
of its tracial correction are bounded in operator norm. -/
theorem equilibrium (hv : 0 < V.cT) (hh : 0 < h)
    (Q : RationalSquare V) (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H σ (V.act y)) (β : ℝ)
    (S : Scale (Z η β)) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ T →
        ∃ ρ : Mat α, P.Equilibrium η β (law η β S) u ρ ∧ ntr ρ = 1 ∧
          (∀ i, Commute ρ (P.T i)) ∧
          Smooth (alphabet P) (s:ℝ)⁻¹ (ρ - 1) (K*((s:ℝ)/u)^2) := by
  obtain ⟨D,hD,hc⟩ := Endpoint.coupling hv hh Q he hi hy ht
  have hb : 0 ≤ sizeBound η β D := by
    have hu := localityFactor_pos η β
    unfold sizeBound
    positivity
  obtain ⟨T,hT,hs'⟩ := threshold (show 0 < 1 + sizeBound η β D by positivity)
  refine ⟨4*(1+sizeBound η β D),T,by positivity,hT,?_⟩
  intro α _ _ _ s P hs u hu ht'
  have hu' : 0 < u := lt_of_lt_of_le (by exact_mod_cast hs) hu
  have hε : 0 ≤ (s:ℝ)⁻¹ := by positivity
  obtain ⟨E,hE⟩ := hc P hs u hu
  have hz : sizeBound η β (D*((s:ℝ)/u)^2) ≤ (1+sizeBound η β D) * ((s:ℝ)/u)^2 := by
    rw [show sizeBound η β (D*((s:ℝ)/u)^2) = sizeBound η β D * ((s:ℝ)/u)^2 by
      unfold sizeBound; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hs₀ := invariant_conserves_basis he hi
  obtain ⟨ρ,hρ,hn,hf,hl⟩ := hE.incoming hs₀ β S hε (hz.trans (hs' _ (by positivity) ht'))
  refine ⟨ρ,identifies (P.base u) hl hf hs₀,hn,hρ.2.1,hρ.2.2.mono hε ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

end Quadratic
end Kpz.ThermalCurrent
