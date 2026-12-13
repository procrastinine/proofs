module

public import Squeezing.QuarticThermalCurvedEnergy
public import Squeezing.QuarticThermalRank

@[expose] public section

/-!
# Suppression of nearly saturated spin sectors

A single inexpensive trial state suffices to bound the Gibbs probability
of a subspace whose energy is higher and dimension is small. The
high-spin counting estimate supplies the dimension bound even when the
curvature vanishes continuously at maximal spin.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Levels

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert

variable {N : ℕ} {K L : Op N} {Edge : Type*} [Fintype Edge]

/-- Estimate the Gibbs weight of a union of levels using a trial state
that need not lie in any one sector. -/
theorem mass_trial (s : Levels K L) (h : (curved K L).toLinearMap.IsSymmetric)
    (p : Fin (2^N) → Prop) [DecidablePred p] {β Δ : ℝ} (hβ : 0 ≤ β)
    {v : Space N} (hv : ‖v‖ = 1) (hg : ∀ i, p i → expval (curved K L) v + Δ ≤ s.energy i) :
    s.mass β p ≤ (∑ i, if p i then (1:ℝ) else 0) * Real.exp (-β*Δ) := by
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨j,hj⟩ := trial_above_level _ h s.B s.energy s.he v hv
  have ht : s.weight β j ≤ ∑ i, s.weight β i :=
    Finset.single_le_sum (fun i _ => (s.positive β i).le) (Finset.mem_univ j)
  rw [mass,div_le_iff₀ (s.partition_pos β),mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i
  · rw [ite_eq_left hi,ite_eq_left hi,one_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    rw [weight,weight,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hg i hi) hβ,mul_le_mul_of_nonneg_left hj hβ]
  · simp [hi]

variable {l r : Edge → Fin N} {J : Edge → ℝ}

/-- The cut gives a level at least $N/72$ below all states with negligible
exchange gain. The estimate holds for every nonnegative temperature
parameter. -/
theorem mass_cut (s : Levels (base l r J) L) (hN : 256 ≤ N) (hL : Rotational L)
    (hcut : Polarized.favorable l r J) (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1)
    (p : Fin (2^N) → Prop) [DecidablePred p] {β : ℝ} (hβ : 0 ≤ β)
    (he : ∀ i, p i → -(N:ℝ)/4 - 1/2 - N/10^6 ≤ s.energy i) :
    s.mass β p ≤ (∑ i, if p i then (1:ℝ) else 0) * Real.exp (-β*((N:ℝ)/72)) := by
  have hn : (256:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨v,hv,hv'⟩ := curved_trial (by omega) l r J hcut s hb
  apply s.mass_trial (curved_symmetric (base_rotational _ _ _) hL) p hβ hv
  intro i hi
  linarith only [he i hi,hv',hn]

/-- A positive but small fixed deficit in the exchange and the total
spin suffices for exponential suppression throughout the matching
temperature interval of antiferromagnetic graphs. -/
theorem mass_near_top (s : Levels (base l r J) L) (hN : 256 ≤ N) (hL : Rotational L)
    (hcut : Polarized.favorable l r J) (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1)
    (p : Fin (2^N) → Prop) [DecidablePred p] {β : ℝ} (hβ : 1/68 ≤ β)
    (hp : ∀ i j, s.d.a i j ≠ 0 → (p j ↔ p i))
    (hc : ∀ i, p i → (N:ℝ)*(N+2)/4 - expval (HybridCasimir.casimir N) (s.B i) ≤
      (1/10^6)*(N:ℝ)^2)
    (he : ∀ i, p i → -(N:ℝ)/4 - 1/2 - N/10^6 ≤ s.energy i) :
    s.mass β p ≤ ((N:ℝ)+1) * Real.exp (-(N:ℝ)/8192) := by
  apply (s.mass_cut hN hL hcut hb p (by linarith : 0 ≤ β) he).trans
  apply (mul_le_mul_of_nonneg_right
    (s.rank_exponential (by omega) p hp hc (by norm_num : (0:ℝ) ≤ 16))
    (Real.exp_pos _).le).trans
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₁ : Real.exp (-16) ≤ 1/65536 := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      _ = (2:ℝ)^16 := by norm_num
      _ ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp 16 := by rw [←Real.exp_nat_mul]; norm_num
  have hn : 0 ≤ (N:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right h₁ hn,mul_le_mul_of_nonneg_right hβ hn,hn]

/-- A lower bound on a level follows directly from its exchange form,
because the axial potential is nonnegative. -/
theorem energy_floor (s : Levels (base l r J) L) (hN : 0 < N)
    (i : Fin (2^N)) (hb : 0 ≤ s.b i) :
    -(N:ℝ)/4 - 1/2 + expval (HybridQuench.exchange l r J) (s.B i) ≤ s.energy i := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : expval (HybridCasimir.casimir N) (s.B i) / (N:ℝ) ≤ ((N:ℝ)+2)/4 := by
    rw [div_le_iff₀ hn]
    linarith only [HybridCap.casimir_upper _ (s.B.norm_eq_one i)]
  have hf : 0 ≤ potential N (s.b i) (s.m i) := by unfold potential; positivity
  have he := level_expval (base l r J) (s.B i) (s.E i) (s.B.norm_eq_one i) (s.hE i)
  change expval (HybridQuench.exchange l r J + ((-1/(N:ℝ):ℝ):ℂ) •
    HybridCasimir.casimir N) (s.B i) = s.E i at he
  rw [form_add,CollectiveTraces.expval_rsmul,div_mul_eq_mul_div,neg_one_mul,neg_div] at he
  unfold energy
  linarith only [he,hf,hc]

end Squeezing.QuarticThermal.Levels
