module

public import Squeezing.BinomialProgression
public import Squeezing.SpinLimit

@[expose] public section

/-!
# A five-point test for squeezing at any time

A small readout error would force the length of a phase chord to be
nearly proportional to m. The same proportionality constant must work
at m, m−1, m+1, 3m and 5m, for some m of order √N. This finite test will
distinguish quadratic and quartic energies even at extremely late times.
A second test controls short arithmetic progressions at every step.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Conjecture SpinBath Exchange GuardHilbert
open scoped InnerProductSpace

/-- The fit error is measured relative to m, the smallest central scale
in the test. L is a common multiplier. -/
structure Fit (N : ℕ) (u : ℝ → ℂ) (δ m L : ℝ) : Prop where
  low : Real.sqrt N / 2048 ≤ m
  high : m ≤ Real.sqrt N / 1024
  big : Real.sqrt N / 8 ≤ L
  small : L ≤ δ*N/4
  center : |L * chord u m - m| ≤ 10^10*δ*m
  left : |L * chord u (m-1) - (m-1)| ≤ 10^10*δ*m
  right : |L * chord u (m+1) - (m+1)| ≤ 10^10*δ*m
  triple : |L * chord u (3*m) - 3*m| ≤ 10^10*δ*m
  quintuple : |L * chord u (5*m) - 5*m| ≤ 10^10*δ*m
  steps : ∀ k : ℕ, (k:ℝ) ≤ Real.sqrt N/32 → ∃ j : ℝ,
    L*chord u j ≤ Real.sqrt N/4 ∧ L*chord u (j+k) ≤ Real.sqrt N/4 ∧
    L*chord u (j+2*k) ≤ Real.sqrt N/4 ∧ L*chord u (j+3*k) ≤ Real.sqrt N/4

variable {N : ℕ} {u : ℝ → ℂ} {v w δ m L : ℝ}

theorem multiplier_lower (hu : ∀ x, ‖u x‖ = 1)
    (hw : 1-δ ≤ |w|) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hr : ‖transverse N v w (state N u)‖^2 ≤ δ^2*N/4) :
    Real.sqrt N / 8 ≤ |v| * ((N:ℝ)/4) := by
  let ψ := state N u
  have hy : ‖jy N ψ‖ ≤ (N:ℝ)/2 := calc
    _ ≤ ‖jy N‖ * ‖ψ‖ := (jy N).le_opNorm _
    _ ≤ _ := by
      rw [show ‖ψ‖=1 from unit N hu,mul_one]
      exact transverse_norm N 1 0 (by norm_num)
  have hz : ‖jz N ψ‖ = Real.sqrt N / 2 := by
    have hsq : ‖jz N ψ‖^2 = (Real.sqrt N / 2)^2 := by
      rw [z_norm _ hu,div_pow,Real.sq_sqrt (by positivity)]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hR : ‖transverse N v w ψ‖ ≤ δ * Real.sqrt N / 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    simpa only [show (2:ℝ)^2=4 by norm_num] using hr
  have hh : ‖(w:ℂ) • jz N ψ‖ ≤ ‖transverse N v w ψ‖ + ‖(v:ℂ) • jy N ψ‖ := by
    have he : (w:ℂ) • jz N ψ = transverse N v w ψ - (v:ℂ) • jy N ψ := by
      rw [HybridCasimir.transverse_split,add_apply,smul_apply,smul_apply,jy,add_sub_cancel_left]
    rw [he]
    exact norm_sub_le _ _
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,hz] at hh
  linarith only [hh,hR,mul_le_mul_of_nonneg_left hy (abs_nonneg v),
    mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg (N:ℝ))]

theorem fit_point (hu : ∀ r, ‖u r‖=1) (hδ : 0 < δ)
    (hv : |v| ≤ δ) (hw : 1-δ ≤ |w|) (hw' : |w| ≤ 1)
    (hm : Real.sqrt N / 2048 ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 5*m)
    (hp : ‖read N u v w r‖^2 ≤ 10^12*δ^2*N) :
    |(|v| * ((N:ℝ)/4)) * chord u r - r| ≤ 10^10*δ*m := by
  have hh : ‖read N u v w r‖ ≤ 10^6*δ*Real.sqrt N := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hp]
  have hc := chord_fit N hu v w r
  rw [abs_of_nonneg hr] at hc
  have he := mul_le_mul_of_nonneg_left hm hδ.le
  have hu' := mul_le_mul_of_nonneg_right hv hr
  have hw1 := mul_le_mul_of_nonneg_right hw hr
  have hw2 := mul_le_mul_of_nonneg_right hw' hr
  have hr1 := mul_le_mul_of_nonneg_left hr' hδ.le
  have hr2 := mul_nonneg hδ.le hr
  rcases abs_le.mp hc with ⟨hl,hu⟩
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,hh,he,hu',hw1,hw2,hr1,hr2]

theorem fit_of_squeezing (hN : 10^10 ≤ N) (hu : ∀ r, ‖u r‖=1)
    (he : ∀ r, u (-r) = u r) (hδ : 0 < δ) (hd : δ ≤ 1/10^12)
    (hs : squeezeWitness (state N u) (δ^2)) :
    ∃ m L : ℝ, Fit N u δ m L := by
  obtain ⟨v,w,hvw,hv,_,hR⟩ := SpinLimit.axis hu he hs
  have hv' : |v| ≤ δ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) hδ.le
    rwa [sq_abs]
  have hw : 1-δ ≤ |w| := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (abs_nonneg _)
    rw [sq_abs]
    nlinarith
  have hw' : |w| ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) zero_le_one
    rw [sq_abs]; nlinarith
  have hL := multiplier_lower hu hw hδ.le (by linarith) hR
  rw [transverse_state,norm_sq] at hR
  have hn : (10:ℝ)^10 ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have herr : (∑ x : Config N, ‖read N u v w (bathCharge x/2)‖^2) ≤
      (2:ℝ)^N * (10^12*δ^2*N) / 10^12 := by
    apply ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)).mp hR).trans
    linarith only [show 0 ≤ δ^2*N*(2:ℝ)^N by positivity]
  obtain ⟨m,hm,hupp,h0,h1,h2,h3,h5⟩ := BinomialWindow.select hN
    (fun x => ‖read N u v w x‖^2) (fun _ => sq_nonneg _) (10^12*δ^2*N)
    (by positivity) herr
  have hb : 1 ≤ m := by
    have hh : 2048 ≤ Real.sqrt N := by
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith
    linarith
  have fit {r : ℝ} := fit_point hu hδ hv' hw hw' hm (r:=r)
  refine ⟨m,|v| * ((N:ℝ)/4),hm,hupp,hL,?_,fit (r:=m) (by linarith) (by linarith) h0,
    fit (r:=m-1) (by linarith) (by linarith) h2,fit (r:=m+1) (by linarith) (by linarith) h1,
    fit (r:=3*m) (by linarith) (by linarith) h3,fit (r:=5*m) (by linarith) le_rfl h5,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hv' hn'.le]
  intro k hk
  obtain ⟨j,hj,hj',s0,s1,s2,s3⟩ := BinomialWindow.progression hN
    (fun x => ‖read N u v w x‖^2) (fun _ => sq_nonneg _) (10^12*δ^2*N)
    (by positivity) herr k hk
  have bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ Real.sqrt N/8)
      (hs : ‖read N u v w r‖^2 ≤ 10^12*δ^2*N) :
      |v| * ((N:ℝ)/4) * chord u r ≤ Real.sqrt N / 4 := by
    have hsqrt := Real.sqrt_nonneg (N:ℝ)
    have hh := fit_point hu hδ hv' hw hw' (m:=Real.sqrt N) (by linarith)
      hr (by linarith) hs
    linarith only [(abs_le.mp hh).2,hr',hsqrt,mul_le_mul_of_nonneg_right hd hsqrt]
  have hk₀ := Nat.cast_nonneg (α:=ℝ) k
  exact ⟨j,bound hj (by linarith) s0,bound (by linarith) (by linarith) s1,
    bound (by linarith) (by linarith) s2,bound (by linarith) hj' s3⟩

theorem Fit.control (h : Fit N u δ m L) (hN : 0 < N) (hd : δ ≤ 1/10^12) :
    0 < m ∧ 0 < L ∧ m/2 ≤ L*chord u m ∧ chord u m ≤ 1/50 := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) h.low
  have hp : 0 < L := lt_of_lt_of_le (by positivity) h.big
  have he : 10^10*δ*m ≤ m/100 := by linarith only [mul_le_mul_of_nonneg_right hd hm.le]
  obtain ⟨hl,hu⟩ := abs_le.mp h.center
  refine ⟨hm,hp,by linarith,?_⟩
  apply (mul_le_mul_iff_of_pos_left hp).mp
  linarith only [hu,h.high,h.big,he,hm]

end Squeezing.ChargeWave
