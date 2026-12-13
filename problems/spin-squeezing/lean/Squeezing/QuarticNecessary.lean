module

public import Squeezing.QuarticBalance
public import Squeezing.RegularProfile

@[expose] public section

/-!
# Three simultaneous restrictions on a quartic quench

A small cost δ² requires a large shear b t. It also requires b N to
be large. In addition to these two restrictions, the observation
time itself must be long enough to realize a gain beyond the
quadratic optimum. The three conclusions hold through time N³/24.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Conjecture QuarticThermal Axial

variable {N : ℕ} {K : Op N} {m L δ t b : ℝ}

private theorem rates {n x : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hs : n ≤ 2048^2*m^2) (ht : 0 ≤ t) (hb : 0 ≤ b) (hd : 0 < δ)
    (hx : 0 < x) (hL : 2*m ≤ δ*n*x)
    (h1 : x ≤ 4*t*(b/n)*m)
    (h2 : 12*(8*t*(1/n^3))*m^3 ≤ 10^6*Real.sqrt δ*x)
    (h3 : 4*x^3 - 12*(8*t*(1/n^3))*m^3 ≤ 33*(10^10*δ*x)) :
    1 ≤ 2*b*t*δ ∧ 1 ≤ 10^12*b*n*Real.sqrt δ ∧
    1 ≤ 10^18*(t+n)*δ^3 := by
  have h4 : n*x ≤ 4*t*b*m := by
    field_simp at h1
    linarith only [h1]
  have h5 : 96*t*m^3 ≤ 10^6*Real.sqrt δ*x*n^3 := by
    field_simp at h2
    linarith only [h2]
  have h6 : 4*x^3*n^3 ≤ 96*t*m^3 + 33*10^10*δ*x*n^3 := by
    field_simp at h3
    linarith only [h3]
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right hm).mp
    linarith only [hL,mul_le_mul_of_nonneg_left h4 hd.le]
  · apply (mul_le_mul_iff_of_pos_right (show 0 < n^2*x by positivity)).mp
    have ha := mul_le_mul_of_nonneg_right h4 (sq_nonneg m)
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ n*x by positivity)
    have hf := mul_le_mul_of_nonneg_left h5 hb
    linarith only [ha,he,hf,show 0 ≤ b*n^3*Real.sqrt δ*x by positivity]
  · have hp := pow_le_pow_left₀ (by positivity) hL 3
    have hq := pow_le_pow_left₀ (by positivity) hL 2
    have hw := mul_le_mul_of_nonneg_left hp ht
    apply (mul_le_mul_iff_of_pos_right (show 0 < x^3*n^3 by positivity)).mp
    have hz := mul_le_mul_of_nonneg_left hs (show 0 ≤ δ*x*n^2 by positivity)
    have ha := mul_le_mul_of_nonneg_left hq (show 0 ≤ δ*x*n^2 by positivity)
    linarith only [h6,hz,ha,hw,show 0 ≤ t*δ^3*x^3*n^3 by positivity,
      show 0 ≤ δ^3*x^3*n^4 by positivity]

theorem Fit.rates (h : Fit N (wave (fun r => (b/(N:ℝ))*r^2+(1/(N:ℝ)^3)*r^4) t) δ m L)
    (hN : 10^10 ≤ N) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ (N:ℝ)^3/24)
    (hd : 0 < δ) (hd' : δ ≤ 1/10^36) :
    1 ≤ 2*b*t*δ ∧ 1 ≤ 10^12*b*N*Real.sqrt δ ∧
    1 ≤ 10^18*(t+N)*δ^3 := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  obtain ⟨hm,hL,_,_⟩ := h.control hn (by linarith)
  let x := m/(2*L)
  have hx : 0 < x := by unfold x; positivity
  have hu : 6*(8*t*(1/(N:ℝ)^3)) ≤ 2 := by
    field_simp
    linarith only [ht']
  have hs : (N:ℝ) ≤ 2048^2*m^2 := by
    have hu := pow_le_pow_left₀ (by positivity) h.low 2
    rw [div_pow,Real.sq_sqrt (by positivity)] at hu
    linarith only [hu]
  have hl : 2*m ≤ δ*N*x := by
    have he : x*(2*L) = m := div_mul_cancel₀ _ (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right h.small hx.le]
  have hh := h.shear hN (by positivity) (by positivity) hu hd' (x:=x) rfl
  have hv := h.balance hN (by positivity) hu hd' (x:=x) rfl
  exact ChargeWave.rates hn' hm hs ht hb hd hx hl hh.1 hh.2
    (by linarith only [(abs_le.mp hv.2).1])

theorem quartic_necessary (hK : Rotational K) (hN : 10^10 ≤ N)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ (N:ℝ)^3/24)
    (hd : 0 < δ) (hd' : δ ≤ 1/10^36)
    (hw : squeezeWitness (Protection.schrodinger
      (K+profile N (potential N b)) t (plusX N)) (δ^2)) :
    1 ≤ 2*b*t*δ ∧ 1 ≤ 10^12*b*N*Real.sqrt δ ∧
    1 ≤ 10^18*(t+N)*δ^3 := by
  have hp : potential N b = fun m => (b/(N:ℝ))*m^2+(1/(N:ℝ)^3)*m^4 := by
    funext m; unfold potential; ring
  rw [hK.witness _ (Rotational.commute_profile hK.z _),evolution] at hw
  have hr := RegularProfile.quartic N hb
  obtain ⟨m,L,hf⟩ := fit_of_squeezing hN (RegularProfile.wave_norm _ _)
    (hr.symmetry t) hd (by linarith) hw
  rw [hp] at hf
  exact hf.rates hN hb ht ht' hd hd'

end Squeezing.ChargeWave
