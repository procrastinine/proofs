module

public import Quench.Potts.Marks.ContactSlice
public import Quench.Potts.Torus.SpinContactEnvelope
public import Quench.Three.Spin.TableLimit

/-!
# Vacuum contribution to a square block of spins

Retain only the vacuum in the exterior time interval. After averaging
over the spatial positions the worst exponent for a time slice falls
below one. Thus a stronger pointwise bound at positive times survives
averaging through the contact.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ z L d : ℝ}

variable {n : ℕ} [NeZero n]

def vacuumBlock (S : RowSpectrum Colour n) (f : Colour → ℝ) (j : ℕ) :=
  ∑ i ∈ Modular.window S origin, ∑ k, S.pairBlock normalization f j n i k

def vacuumSlice (S : RowSpectrum Colour n) (f : Colour → ℝ) (j t : ℕ) :=
  S.markSlice normalization f j t (n-t) (Modular.window S origin)

theorem vacuumBlock_nonneg (S : RowSpectrum Colour n) (f : Colour → ℝ) (j : ℕ) :
    0 ≤ vacuumBlock S f j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => S.pairBlock_nonneg _ _ _ _ _ _

theorem vacuum_average (S : RowSpectrum Colour n) (f : Colour → ℝ) (j : ℕ) (A : ℝ) :
    vacuumBlock S f j / A =
      Heat.window j n (fun t _ => vacuumSlice S f j t / A) := by
  rw [vacuumBlock,S.pairBlock_slice]
  simp only [Heat.window,vacuumSlice,div_eq_mul_inv,Heat.intervalMean_mul]

theorem Reference.slice_bound (h : Reference f γ ζ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) [NeZero n] (S : RowSpectrum Colour n), S.Orthonormal →
      ∀ j : ℕ, 0 < j → j ≤ n → ∀ t : ℕ, 2*t ≤ n →
        vacuumSlice S f j t / ceiling f γ n ≤
          B * ((n:ℝ)/j) * ((n:ℝ)/(t+1:ℕ))^(ζ+γ-1) := by
  obtain ⟨U,hU,hu⟩ := ceiling_point h.record_exp h.decay_exp h.subcritical
  have ha : 1 < ζ+γ := by linarith [h.decay_exp,h.record_exp,pi_pos]
  let c := U*exp 4*exp 4
  have hc : 0 < c := by unfold c;positivity
  have hb := powerSumCost_pos ha
  refine ⟨2*c*powerSumCost (ζ+γ),by positivity,?_⟩
  intro n _ S hS j hj hn t ht
  have hn' := hj.trans_le hn
  let i : Fin n := ⟨t,by omega⟩
  have he : span i = t := by unfold span i;dsimp; omega
  have h₁ (p : Fin n) : |correlation normalization f i p| ≤
      c*((n:ℝ)/(max t (span p)+1:ℕ))^(ζ+γ) * ceiling f γ n := by
    simpa only [he,c,mul_one,div_one] using
      (hu f h.centred h.unit n hn' n n 1 1 one_pos one_pos (by simp) (by simp) i p)
  have hp := ceiling_pos h.centred h.unit γ hn'
  rw [div_le_iff₀ hp]
  refine (hS.markSlice_space calibrated f i hj hn _).trans ?_
  have hg := sum_le_sum (s := univ) fun p _ => h₁ p
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hg
  have hf := space_sum (n := n) ha h.subcritical hn' t
  have hv := hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf hc.le) hp.le)
  exact (mul_le_mul_of_nonneg_left hv (show 0 ≤ 2/(j:ℝ) by positivity)).trans_eq (by ring)

variable {ι : Type*} {v : Ultrafilter ι} {N J : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)}

theorem Reference.square_upper (h : Reference f γ ζ) (hs : ζ+γ < 2)
    (hn : Tendsto N v atTop) (ho : ∀ i, (S i).Orthonormal)
    (hj : Tendsto (fun i => (J i:ℝ)/N i) v (𝓝 z)) (hz : z ∈ Set.Ioo (0:ℝ) (1/2))
    (hg : Away v N (fun i t => vacuumSlice (S i) f (J i) t / ceiling f γ (N i)) L (4/15))
    (hL : 0 ≤ L) (hd : L * (2/(1-4/15)*z^(-(4/15:ℝ))) < d) :
    ∀ᶠ i in v, vacuumBlock (S i) f (J i) / ceiling f γ (N i) ≤ d := by
  obtain ⟨B,hB,hb⟩ := h.slice_bound
  simp only [vacuum_average]
  have ha : 0 ≤ ζ+γ-1 := by linarith [h.decay_exp,h.record_exp,pi_pos]
  refine hg.window_upper hL hn hj ⟨hz.1,by linarith [hz.2]⟩ ha
    (by linarith) (by norm_num) (by norm_num) (B := B * (2/z)) ?_ hd
  filter_upwards [hj.eventually (lt_mem_nhds (half_lt_self hz.1)),
    hj.eventually (gt_mem_nhds hz.2)] with i hi hi'
  change z/2 < (J i:ℝ)/N i at hi
  change (J i:ℝ)/N i < 1/2 at hi'
  have hn' : 0 < (N i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N i))
  have hj' : 0 < J i := by
    by_contra! h'
    simp [Nat.eq_zero_of_le_zero h'] at hi
    linarith [hz.1]
  have hx : 2*J i ≤ N i := by exact_mod_cast
    (show (2:ℝ)*J i ≤ N i by linarith [(div_lt_iff₀ hn').mp hi'])
  have hy : (N i:ℝ)/J i ≤ 2/z := by
    rw [div_le_div_iff₀ (by positivity) hz.1]
    linarith [(lt_div_iff₀ hn').mp hi]
  intro t ht
  refine (hb _ _ (ho i) _ hj' (by omega) t (by omega)).trans ?_
  gcongr

end Quench.Potts.Three.Magnetic
end
