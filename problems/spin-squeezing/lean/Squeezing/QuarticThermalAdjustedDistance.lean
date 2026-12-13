module

public import Squeezing.QuarticThermalAdjustedWeight

@[expose] public section

/-!
# Thermal stability under a small invariant modulation

A bound on the isotropic Gibbs mean of $U$ suffices to compare the
physical Gibbs states of the two axial models. The comparison is uniform
over all observables of bounded operator norm.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open Distance

namespace Distance

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem modulation {V W T u F G : ι → ℝ} {M B R : ℝ}
    (hv : ∀ i, 0 < V i) (hw : ∀ i, 0 < W i)
    (hu : ∀ i, 0 ≤ u i) (hwt : ∀ i, W i ≤ T i)
    (hvw : ∀ i, |V i - W i| ≤ 16*T i*u i)
    (hf : ∀ i, |F i| ≤ M) (hg : ∀ i, |F i - G i| ≤ B*u i)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hr : (∑ i, T i) ≤ R * ∑ i, W i) :
    |avg V F - avg W G| ≤ (32*M+B) * R * avg T u := by
  let a := avg V F
  have ha : |a| ≤ M := avg_bound hv hf
  have ht (i : ι) : 0 < T i := (hw i).trans_le (hwt i)
  let z (i : ι) := (V i - W i)*(F i-a) + W i*(F i-G i)
  have hz : (∑ i, z i) = (a - avg W G)*(∑ i, W i) := by
    have he (i : ι) : z i = (V i*F i-a*V i) + (a*W i - W i*G i) := by unfold z; ring
    have h₁ : a * (∑ i,V i) = ∑ i, V i*F i := div_mul_cancel₀ _ (positive hv).ne'
    have h₂ : avg W G * (∑ i,W i) = ∑ i, W i*G i := div_mul_cancel₀ _ (positive hw).ne'
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,h₁,sub_self,zero_add,sub_mul,h₂]
  have hp (i : ι) : |z i| ≤ (32*M+B)*(T i*u i) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (hw i)]
    have h₁ : |F i-a| ≤ 2*M := (abs_sub _ _).trans ((add_le_add (hf i) ha).trans_eq
      (by ring))
    have h₂ := mul_le_mul (hvw i) h₁ (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (ht i).le) (hu i))
    have h₃ := mul_le_mul (hwt i) (hg i) (abs_nonneg _) (ht i).le
    exact (add_le_add h₂ h₃).trans_eq (by ring)
  have hsum : |∑ i, z i| ≤ (32*M+B)*∑ i, T i*u i := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hp i)
  have hμ : 0 ≤ avg T u :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ht i).le (hu i)) (positive ht).le
  have hμ' : avg T u * (∑ i,T i) = ∑ i,T i*u i := div_mul_cancel₀ _ (positive ht).ne'
  rw [hz,abs_mul,abs_of_pos (positive hw),←hμ'] at hsum
  apply (mul_le_mul_iff_left₀ (positive hw)).mp
  apply hsum.trans
  have h := mul_le_mul_of_nonneg_left hr
    (mul_nonneg (show 0 ≤ 32*M+B by positivity) hμ)
  linarith only [h]

end Distance

variable {N : ℕ} {K U : Op N}

def transferCost (N : ℕ) := ((N:ℝ)+1)*Real.exp 1

theorem cost_pos (N : ℕ) : 0 < transferCost N := by unfold transferCost; positivity

namespace Levels

variable (s : Levels K U)

theorem average (β : ℝ) : avg (s.isotropic β) s.b = gibbs K U β := by
  rw [gibbs_diagonal K U β s.B s.E s.hE]
  simp_rw [level_expval _ _ _ (s.B.norm_eq_one _) (s.hb _)]
  rfl

theorem stability (hN : 256 ≤ N) (h : Modulation K U) {β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 64) (A G : Op N) {M B : ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hf : ∀ v, ‖v‖=1 → |expval A v| ≤ M)
    (hg : ∀ i, |expval A (s.B i) - expval G (s.B i)| ≤ B*s.b i) :
    |gibbs (adjusted K U) A β - gibbs (K + profile N (potential N 1)) G β| ≤
      (32*M+B)*transferCost N*gibbs K U β := by
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_diagonal _ _ _ s.B _ s.adjusted_eigen,
    gibbs_diagonal _ _ _ s.B _ (profile_eigenbasis s.B s.E s.m s.hE s.hm _),
    ←s.average]
  exact Distance.modulation (V := s.tilted β) (W := s.quadratic β)
    (T := s.isotropic β) (F := fun i => expval A (s.B i)) (G := fun i => expval G (s.B i))
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) (fun i => (h.range s i).1)
    (s.quadratic_le hβ.1) (s.weight_change h hβ) (fun i => hf _ (s.B.norm_eq_one i))
    hg hm hb (s.central_partition hN hβ.2)

end Levels

theorem adjusted_compare_form (hN : 256 ≤ N) (h : Modulation K U)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64) (A : Op N)
    {M : ℝ} (hm : 0 ≤ M) (hf : ∀ v, ‖v‖=1 → |expval A v| ≤ M) :
    |gibbs (adjusted K U) A β - gibbs (K + profile N (potential N 1)) A β| ≤
      32*M*transferCost N*gibbs K U β := by
  obtain ⟨s⟩ := levels h.base h.spin h.commute
  simpa only [add_zero] using s.stability hN h hβ A A hm (le_refl 0) hf (by simp)

theorem adjusted_compare (hN : 256 ≤ N) (h : Modulation K U)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64) (A : Op N) :
    |gibbs (adjusted K U) A β - gibbs (K + profile N (potential N 1)) A β| ≤
      32*‖A‖*transferCost N*gibbs K U β :=
  adjusted_compare_form hN h hβ A (norm_nonneg _) (norm_bound A)

variable {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

theorem adjusted_energy_gap (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (h : Modulation (base l r J) U) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64) :
    let H := adjusted (base l r J) U
    let G := magnet l r J 1
    |gibbs H H β - gibbs G G β| ≤
      (32*((2*D+1)*N)+N)*transferCost N*gibbs (base l r J) U β := by
  obtain ⟨s⟩ := levels h.base h.spin h.commute
  have hn : 0 < N := by omega
  have hw := adjusted_bounds hn habs hneg h
  apply s.stability hN h hβ _ _ (by positivity) (by positivity)
    (fun v hv => abs_le.mpr (hw.full_width hn hD v hv))
  intro i
  rw [level_expval _ _ _ (s.B.norm_eq_one i) (s.adjusted_eigen i)]
  have hg : expval (magnet l r J 1) (s.B i) = s.E i + potential N 1 (s.m i) :=
    level_expval _ _ _ (s.B.norm_eq_one i)
      (profile_eigenbasis s.B s.E s.m s.hE s.hm (potential N 1) i)
  rw [hg]
  exact s.energy_change h hn i

end Squeezing.QuarticThermal
