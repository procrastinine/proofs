import Kpz.ThermalTransport.ColourControl
import Kpz.ThermalCurrent.VertexBasis

/-!
# From finite differences to the thermal interior estimate

For a product of invariant blocks, an isolated marked site is averaged
against normalized trace. This compensates the full cost of selecting
the site. A fourth power of the total order, block size and number of
sweeps suffices to keep the remaining activity uniformly bounded.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Difference

variable {K C D θ : ℝ} {p s k J l r : ℕ}

theorem interior_scale (hK : 0 ≤ K) (hθ : θ < 1)
    (h₁ : K ≤ D) (h₂ : 32*C/(1-θ) ≤ D) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsize : D * ((1+J+l+k:ℕ):ℝ)^(max p 4) * sqrt r ≤ s) :
    K * ((1+J:ℕ):ℝ)^p ≤ s ∧
    Difference.activity l (2*weight θ (C*(1+(J:ℝ))/s) J k) * sqrt r ≤ 1 := by
  let z := ((1+J+l+k:ℕ):ℝ)
  have hd := hK.trans h₁
  have hz : 1 ≤ z := by unfold z; exact_mod_cast (show 1 ≤ 1+J+l+k by omega)
  have hj : ((1+J:ℕ):ℝ) ≤ z := Nat.cast_le.mpr (by omega)
  have hj' : (J:ℝ)+1 ≤ z := by unfold z; push_cast; linarith
  have hl : (l:ℝ)+1 ≤ z := by unfold z; push_cast; linarith
  have hk : (k:ℝ)+1 ≤ z := by unfold z; push_cast; linarith
  have hθ' : 0 < 1-θ := sub_pos.mpr hθ
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  change D * z^(max p 4) * sqrt r ≤ s at hsize
  constructor
  · refine le_trans ?_ hsize
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr (by exact_mod_cast hr)))
    exact mul_le_mul h₁ ((pow_le_pow_left₀ (by positivity) hj p).trans
      (pow_le_pow_right₀ hz (le_max_left _ _))) (by positivity) hd
  · have hx : (l+1:ℝ) * (J+1:ℝ) * (k+1:ℝ) * (1+(J:ℝ)) ≤ z^(max p 4) := by
      refine le_trans (b := z^4) ?_ (pow_le_pow_right₀ hz (le_max_right _ _))
      rw [show z^4 = z*z*z*z by ring,add_comm 1 (J:ℝ)]
      gcongr
    refine le_trans (b := (D * z^(max p 4) * sqrt r) / s) ?_ ((div_le_one hs').mpr hsize)
    calc
      _ = ((32*C/(1-θ)) * ((l+1:ℝ) * (J+1:ℝ) * (k+1:ℝ) * (1+(J:ℝ))) * sqrt r) / s := by
        unfold Difference.activity Difference.weight
        ring
      _ ≤ _ := by gcongr

variable {d N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {h : Two d}

/-- The estimate holds for every product of invariant interval states. -/
theorem independent_of_control (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ' : θ < 1) (p : ℕ) :
    ∃ C' θ' : ℝ, 0 < C' ∧ 0 < θ' ∧ θ' < 1 ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (R : Gate α d) (s : ℕ), 1 ≤ s →
        (∀ {n x : ℕ} (hx : x+2 ≤ n) (J : ℕ), K*((1+J:ℕ):ℝ)^p ≤ s →
          Control R (Turn.currents η V n x) (bondSites hx) J θ (C*(1+(J:ℝ))/s)) →
        ∀ {k J l r x : ℕ}, C' * ((1+J+l+k:ℕ):ℝ)^(max p 4) * sqrt r ≤ s → x+2 ≤ r →
        ∀ {P : Obs d r} {L : List (Finset (Fin r))}, 0 ≤ P → ntr P = 1 →
          Independent V P l univ L →
          blockNorm P ((R.TcU^[k]) (padL d 0 r x 2 (η.jcur2 (V.act v)))) ≤
            C' * (θ'^k + (r:ℝ)/2^J) := by
  let M := ‖fun a => η.jcur2 (V.T a)‖
  let A := (∑ a, ‖(v a:ℂ)‖) * normConstant M
  let D := max (max 1 A) (max K (32*C/(1-θ)))
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have h₁ : K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 32*C/(1-θ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ : A ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hr : 0 < rate θ := by unfold rate; linarith
  refine ⟨D,rate θ,hD,hr,rate_lt hθ',?_⟩
  intro α _ _ _ R s hs hctrl k J l r x hsize hx P L hp' hn hp
  have hr' : 1 ≤ r := by omega
  obtain ⟨hj',ha⟩ := interior_scale hK hθ' h₁ h₂ hr' hs hsize
  have estimate := rate_linear hp' hn hp (hctrl hx J hj') hθ hθ' (by positivity)
    (Turn.currents_norm η V r x hx) (bondSites_card hx).le hr' ha (fun a => (v a:ℂ))
  rw [← Turn.currents_lin] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))

/-- Specialization to every renewal composition of the Gibbs state. -/
theorem inside_of_control (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ' : θ < 1) (p : ℕ) :
    ∃ C' θ' : ℝ, 0 < C' ∧ 0 ≤ θ' ∧ θ' < 1 ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (R : Gate α d) (s : ℕ), 1 ≤ s →
        (∀ {n x : ℕ} (hx : x+2 ≤ n) (J : ℕ), K*((1+J:ℕ):ℝ)^p ≤ s →
          Control R (Turn.currents η V n x) (bondSites hx) J θ (C*(1+(J:ℝ))/s)) →
        ∀ β : ℝ, InsideBound η β (V.act v) R s C' θ' (max p 4) := by
  obtain ⟨D,ρ,hD,hρ,hρ',h⟩ := independent_of_control η V v hK hC hθ hθ' p
  refine ⟨D,ρ,hD,hρ.le,hρ',?_⟩
  intro α _ _ _ R s hs hctrl β k J l r x _ _ hsize js hj hl hx
  obtain ⟨L,hp⟩ := independent_chain he hi β js hj hl
  obtain ⟨hp',hn⟩ := segment_state (chain η β js) ((chain_length _ _ _).trans hj)
  have estimate := h α R s hs hctrl hsize hx hp' hn hp
  refine estimate.trans ?_
  have hr' : 1 ≤ r := by omega
  have hr'' : (r:ℝ) ≤ (r:ℝ)^2 := le_self_pow₀ (by exact_mod_cast hr') (by decide)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hr'' (by positivity))) hD.le

end Kpz.ThermalTransport
