module

public import Squeezing.QuarticThermalCrossing
public import Squeezing.AxialQuartic
public import Squeezing.Dimers

@[expose] public section

/-!
# Energy-matched thermal order across the quadratic-to-quartic family

For all quadratic coefficients between zero and one, the same signed
exchange graph supports an energy-matched, easy-plane ordered Gibbs state.
Both the coupling constants and the temperature interval are independent
of the number of spins. The axial second moment is bounded by a constant
times $N^{3/2}$ throughout and by a constant times $N$ at any fixed
positive quadratic coefficient.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators Exchange HybridCasimir HybridGibbs Conjecture Axial
open GuardHilbert

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

theorem width_of_extra (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (A : Op N) (ha : ∀ v : Space N, ‖v‖ = 1 → 0 ≤ expval A v ∧ expval A v ≤ N)
    (v : Space N) (hv : ‖v‖ = 1) :
    -(N:ℝ)/16 - expval (casimir N) v/N ≤ expval (base l r J + A) v ∧
      expval (base l r J + A) v ≤ (2*D+1)*N := by
  have hf := Polarized.exchange_bounds l r J v hv
  have hc : 0 ≤ expval (casimir N) v/N :=
    div_nonneg (casimir_nonneg v) (Nat.cast_nonneg _)
  rw [form_add,base,form_add,CollectiveTraces.expval_rsmul,div_mul_eq_mul_div,neg_one_mul]
  simp only [neg_div]
  constructor
  · linarith only [hf.1,hneg,(ha v hv).1]
  · linarith only [hf.2,habs,hc,(ha v hv).2]

theorem potential_bounds (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (v : Space N) (hv : ‖v‖=1) :
    0 ≤ expval (profile N (potential N b)) v ∧
    expval (profile N (potential N b)) v ≤ N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  constructor
  · rw [←profile_const 0 v hv]
    apply profile_compare
    intro m _
    unfold potential
    positivity
  · have h : expval (profile N (potential N b)) v ≤
        expval (profile N (fun _ => (N:ℝ))) v := by
      apply profile_compare
      intro m hm
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) hm 2
      rw [sq_abs] at h₂
      have h₄ := pow_le_pow_left₀ (sq_nonneg m) h₂ 2
      have hq : b*m^2/N ≤ N/4 := by
        rw [div_le_iff₀ hn]
        linarith only [h₂,mul_le_mul_of_nonneg_right hb' (sq_nonneg m)]
      have hr : m^4/(N:ℝ)^3 ≤ N/16 := by
        rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^3)]
        linarith only [h₄]
      unfold potential
      linarith
    rw [profile_const _ _ hv] at h
    exact h

theorem bounds (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D b : ℝ} (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : Bounds (magnet l r J b) D :=
  ⟨symmetric _ _ _ _, conserved _ _ _ _,
    width_of_extra l r J habs hneg _ (potential_bounds hN hb hb'),
    easy_plane (base_rotational _ _ _) _ (potential_outward _ hb)⟩

/-- Retain the quartic term for the bound even when the quadratic
coefficient tends to zero or vanishes exactly. -/
theorem uniform_axial (hN : 0 < N) {K : Op N} (hK : Rotational K)
    {b : ℝ} (hb : 0 ≤ b) (β : ℝ) (hβ : 0 < β) :
    gibbs (K + profile N (potential N b)) ((jz N)^2) β ≤
      Real.exp (1/4) * ((N:ℝ) * Real.sqrt N / (2 * Real.sqrt β) + 1/4) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let a := 1/((N:ℝ)*Real.sqrt N)
  let u := 1/Real.sqrt β
  let G (m : ℝ) := b*m^2/N + (u*(a*m^2)+(max 0 (a*m^2-u/2))^2)
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 < u := by unfold u; positivity
  have hg : Confining G (u*a) := by
    have hm := Confining.monotone (f := fun t => b*t/N)
      (fun _ _ _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hb) hn.le)
    have h := hm.add (confining_envelope a u ha.le)
    rw [zero_add] at h
    exact h
  have hq (m : ℝ) : m^4/(N:ℝ)^3 = (a*m^2)^2 := by
    unfold a
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hn.le]
    ring
  have hf (m : ℝ) : potential N b m ≤ G m ∧ G m ≤ potential N b m + u^2/4 := by
    obtain ⟨h₁,h₂⟩ := quadratic_envelope (a*m^2) u (by positivity)
    unfold potential G
    rw [hq]
    constructor <;> linarith only [h₁,h₂]
  apply (perturbed_bound K hK.symmetric hK.x hK.y hK.z _ _ _ β _
    (mul_pos hu ha) hβ hg hf).trans
  have h₁ : β * (u^2/4) = 1/4 := by
    unfold u
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have h₂ : β*u = Real.sqrt β := by
    unfold u
    field_simp
    rw [Real.sq_sqrt hβ.le]
  rw [h₁,←mul_assoc β u a,h₂]
  unfold a
  exact le_of_eq (by field_simp)

theorem positive_axial (hN : 0 < N) {K : Op N} (hK : Rotational K)
    {b : ℝ} (hb : 0 < b) (β : ℝ) (hβ : 0 < β) :
    gibbs (K + profile N (potential N b)) ((jz N)^2) β ≤
      (N:ℝ)/(2*(β*b)) + 1/4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (confining_bound K hK.symmetric hK.x hK.y hK.z _ _ β
    (div_pos hb hn) hβ (potential_confining N b)).trans
  exact le_of_eq (by field_simp)

/-- The exchange hypotheses are independent of the axial coefficient.
The thermal energy, both second moments, and the product energy all
belong to the same finite spin Hamiltonian. -/
theorem thermal_match (hN : 256 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D b : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let H := magnet l r J b
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧
      gibbs H ((jz N)^2) β ≤
        Real.exp (1/4)*((N:ℝ)*Real.sqrt N/(2*Real.sqrt (Polarized.hot D))+1/4) ∧
      (0 < b → gibbs H ((jz N)^2) β ≤ (N:ℝ)/(2*(β*b))+1/4) := by
  have hn : 0 < N := by omega
  have h := bounds hn l r J habs hneg hb hb'
  obtain ⟨β,hβ,hE,hp⟩ := h.crossing hN hD (energy hn l r J hb') (below hn l r J hcut b)
  have hd := Polarized.hot_positive hD
  have ht := hd.trans_le hβ.1
  refine ⟨β,hβ,hE,hp,?_,fun hpos => positive_axial hn (base_rotational _ _ _) hpos β ht⟩
  apply (uniform_axial hn (base_rotational l r J) hb β ht).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add_left
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβ.1) (by norm_num))

/-- A fixed antiferromagnetic dimer of strength $-2$ per 64 spins gives
a concrete sequence for every coefficient in $[0,1]$. -/
theorem dimer_match (n : ℕ) (hn : 4 ≤ n) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let N := 64*n
    let H := magnet (Dimers.left n) (Dimers.right n) (Dimers.weight n) b
    ∃ β ∈ Set.Icc (Polarized.hot (1/32)) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧
      gibbs H ((jz N)^2) β ≤
        Real.exp (1/4)*((N:ℝ)*Real.sqrt N/(2*Real.sqrt (Polarized.hot (1/32)))+1/4) ∧
      (0 < b → gibbs H ((jz N)^2) β ≤ (N:ℝ)/(2*(β*b))+1/4) :=
  thermal_match (by omega : 256 ≤ 64*n) _ _ _ (by norm_num : (0:ℝ) ≤ 1/32)
    (Dimers.absolute n) (Dimers.mass n) (Dimers.favorable n) hb hb'

end Squeezing.QuarticThermal
