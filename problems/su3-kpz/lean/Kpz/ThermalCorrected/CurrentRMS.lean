import Kpz.ThermalCorrected.CurrentStrip

/-!
# The equilibrium size of a current wave

At time zero the symmetrized correlation dominates half of each
ordinary second moment. The total current mass is bounded uniformly
in momentum, so the free wave has norm of order the square root of
its length. A fixed perturbation at both ends preserves this order.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {μ : Measure ℝ} {χ D : ℝ}

theorem Signal.thermal (hs : Signal μ 1 D (N*χ) β H H J) (hh : Hᴴ = H)
    (hN : 0 < N) (hχ : 0 < χ) (hm : μ.real Set.univ ≤ B) :
    thermalNorm H β J ≤ Real.sqrt (2*χ*(B+D^2))*Real.sqrt N := by
  have hs₀ := hs 0 (by simp)
  rw [evo_zero_time,charFun_zero,Complex.ofReal_re,div_one] at hs₀
  have ha := (le_abs_self _).trans hs₀
  have hb : 0 ≤ B := measureReal_nonneg.trans hm
  have hc : (symPair H β J J).re ≤ (B+D^2)*(N*χ) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have hp := gibbs_nonneg H Jᴴ β hh
  rw [conjTranspose_conjTranspose] at hp
  rw [symPair,Complex.div_ofNat_re,Complex.add_re] at hc
  apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (by positivity)).mp
  rw [thermalNorm_sq _ _ _ hh,mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

theorem free_wave (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ}
        {i : ℕ → Fin (edges n)}, CentralBlock i (r^a) r → ∀ k,
        thermalNorm (free η α (edges n)) β (currentWave α η q i (r^a) k) ≤
          C*Real.sqrt (↑(r^a)) := by
  obtain ⟨B,hB,hb⟩ := (G.charge q hc hp).spectrum.symm.currentBound
  obtain ⟨S,D,hS,hD,h⟩ := view_signal G hc hp hq 0
  refine ⟨Real.sqrt (2*G.susceptibility q*(B+D^2)),by positivity,fun a ha => ?_⟩
  filter_upwards [h a ha, eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop S)] with r hr h₁ h₂
  intro α _ _ _ n i hi k
  have hX : Perturbation (endSite false (edges n)) (0 : Joint α d (edges n+1)) 0 :=
    ⟨zero_onSite _,conjTranspose_zero,norm_zero.le⟩
  have hv := View.central (η:=η) (q:=q) (k:=k) hX hi
  rw [add_zero] at hv
  have hsig := hr hv (T:=1) zero_lt_one (by simpa using h₂)
  exact hsig.thermal (free_herm _) (pow_pos h₁ _) hp (hb k)

theorem local_wave (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) (w m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ}
        {i : ℕ → Fin (edges n)} {X Y : Joint α d (edges n+1)}
        {x y : Fin (edges n+1)}, CentralBlock i (r^a) r → w ≤ edges n →
        InBall x w X → InBall y w Y → ‖X‖ + ‖Y‖ ≤ B → (X+Y)ᴴ = X+Y →
        ∀ k, let J := currentWave α η q i (r^a) k
             let K := free η α (edges n)+(X+Y)
             thermalNorm K β J ≤ C*Real.sqrt (↑(r^a)) ∧
             ∀ t : ℝ, |t| ≤ 2^m*|β| → ‖imaginary K t J‖ ≤ C*↑(r^a) := by
  obtain ⟨D,hD,hf⟩ := free_wave G hc hp hq
  let θ := (2:ℝ)^m*|β|
  let c := stripCost η θ w * B
  let E := Real.exp (θ*c)^2
  have hE : 0 < E := by unfold E; positivity
  refine ⟨max (E*D) (E*(stripCost η θ 1*‖η.jcur2 q‖)),lt_of_lt_of_le
    (by positivity) (le_max_left ..),fun a ha => ?_⟩
  filter_upwards [hf a ha] with r hr
  intro α _ _ _ n i X Y x y hi hw hx hy hv hxy k J K
  have hK : Kᴴ = K := by unfold K; rw [conjTranspose_add,free_herm,hxy]
  have he := strip_current (free_herm η) hK (mul_nonneg (stripCost_pos η θ w).le hB)
    (fun t ht => strip_ends hx hy hw hv ht η)
    (le_mul_of_one_le_left (abs_nonneg β) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))) J
  constructor
  · refine he.1.trans ((mul_le_mul_of_nonneg_left (hr hi k) hE.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)
  · intro t ht
    refine (he.2 _ ht).trans ((mul_le_mul_of_nonneg_left (strip_wave η q i _ k ht) hE.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end Kpz.ThermalTransport.FiniteRow

