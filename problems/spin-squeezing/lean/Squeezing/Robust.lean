module

public import Squeezing.GuardHilbert
public import Squeezing.OAT
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


/-! Finite-size constants for the weak-anisotropy path. The perturbation has
strength ε=N⁻¹⁶ and norm at most ε N. The gap of the exchange term is
at least 1/(2 N⁴). These conservative exponents suffice for scalability. -/
namespace Squeezing.Robust
open Squeezing.GuardHilbert

/-- Instantiation of the energy and Duhamel bound at the OAT witness time.
Here T is physical time and u=εT is the effective Kac time. -/
theorem path_error (N u : ℝ) (hN : 1 ≤ N) (hu : u ≤ 2*N) :
    (1+N*u)*Real.sqrt (2*(N/N^16)/(1/(2*N^4))) ≤ 6/N^3 := by
  have hn : 0 < N := by linarith
  have hleak : Real.sqrt (2*(N/N^16)/(1/(2*N^4))) ≤ 2/N^5 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have h : 2*(N/N^16)/(1/(2*N^4)) = 4/N^11 := by field_simp; ring
    rw [h,div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ = 4*N^10 := by ring
      _ ≤ 4*N^11 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hN (by decide : 10 ≤ 11)) (by norm_num)
      _ = _ := by ring
  have hg : 1+N*u ≤ 3*N^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu hn.le, one_le_pow₀ hN (n:=2)]
  calc
    _ ≤ (3*N^2)*(2/N^5) := mul_le_mul hg hleak (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Transferring a collective squeezing witness to a nearby state.
The operators are the measured axis A and the polarization direction X. -/
theorem stable_witness (A X : E →L[ℂ] E) (ψ φ : E) (N : ℝ) (hN : 4 ≤ N)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hA : ‖A‖ ≤ N/2) (hX : ‖X‖ ≤ N/2)
    (hclose : ‖φ-ψ‖ ≤ 6/N^3)
    (hsig : N/4 ≤ |expval X ψ|) (hvar : variance A ψ ≤ 6*Real.sqrt N) :
    N/8 ≤ |expval X φ| ∧ N * variance A φ / (expval X φ)^2 ≤ 512 / Real.sqrt N := by
  have hn : 0 < N := by linarith
  have hroot : 2 ≤ Real.sqrt N := (Real.le_sqrt (by norm_num) hn.le).2 (by linarith)
  have hN3 : (4:ℝ)^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hN 3
  have hsmall : ‖φ-ψ‖ ≤ 1/8 := hclose.trans (by
    apply (div_le_iff₀ (by positivity : 0 < N^3)).2; linarith)
  have hm : |expval X φ-expval X ψ| ≤ N/8 := by
    calc
      _ ≤ 2*‖X‖*‖φ-ψ‖ := expval_stability X ψ φ hψ hφ
      _ ≤ (2*(N/2))*(1/8) :=
        mul_le_mul (by linarith) hsmall (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs : N/8 ≤ |expval X φ| := by
    have htriangle : |expval X ψ| ≤ |expval X φ-expval X ψ| + |expval X φ| := by
      rw [abs_sub_comm]
      simpa using! abs_add_le (expval X ψ-expval X φ) (expval X φ)
    linarith
  have hm2 := (sq_le_sq₀ (by positivity : 0 ≤ N/8) (abs_nonneg _)).2 hs
  rw [sq_abs] at hm2
  have hMpos : 0 < (expval X φ)^2 := lt_of_lt_of_le (by positivity) hm2
  have hA2 := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ N/2)).2 hA
  have hv : variance A φ ≤ 8*Real.sqrt N := by
    have hdelta : |variance A φ-variance A ψ| ≤ 9/N := by
      calc
        _ ≤ 6*‖A‖^2*‖φ-ψ‖ := variance_stability A ψ φ hψ hφ
        _ ≤ (6*(N/2)^2)*(6/N^3) :=
          mul_le_mul (by linarith) hclose (norm_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have h9 : 9/N ≤ 2*Real.sqrt N := by
      apply (div_le_iff₀ hn).2
      nlinarith [mul_le_mul_of_nonneg_right hroot hn.le]
    linarith [(le_abs_self (variance A φ-variance A ψ)).trans hdelta]
  refine ⟨hs,(div_le_div_iff₀ hMpos (Real.sqrt_pos.2 hn)).2 ?_⟩
  calc
    _ ≤ (N*(8*Real.sqrt N))*Real.sqrt N := by gcongr
    _ = 8*N^2 := by
      calc _ = 8*N*(Real.sqrt N)^2 := by ring
           _ = _ := by rw [Real.sq_sqrt hn.le]; ring
    _ ≤ _ := by nlinarith only [hm2]

/-- A finite-size local theorem at the representation boundary. The ideal
state realizes the exact OAT coordinate moments; the physical path state
satisfies the gap-protection estimate. All constants and the readout axis
are fixed uniformly. The paper identifies each input on the qubit chain. -/
theorem local_squeezing (n : ℕ) (hn : 2 ≤ n)
    (actual ideal : ℝ → E) (axis : ℝ → E →L[ℂ] E) (X : E →L[ℂ] E)
    (xbound : ‖X‖ ≤ OAT.particles n/2)
    (abound : ∀ μ, ‖axis μ‖ ≤ OAT.particles n/2)
    (hnorm : ∀ μ, ‖ideal μ‖=1 ∧ ‖actual μ‖=1)
    (hmean : ∀ μ, expval X (ideal μ) =
      OAT.particles n / 2 * (OAT.oneTrace (n+1) μ OAT.X).re)
    (hwit : ∀ μ, (expval X (ideal μ))^2 ≠ 0 →
      OAT.particles n * variance (axis μ) (ideal μ) / (expval X (ideal μ))^2 =
        OAT.witnessXiSq n μ)
    (hprotect : ∀ μ, 0 ≤ μ →
      ‖actual μ-ideal μ‖ ≤ (1+OAT.particles n*(OAT.particles n*μ))*
        Real.sqrt (2*(OAT.particles n/(OAT.particles n)^16)/(1/(2*(OAT.particles n)^4)))) :
    ∃ μ, 0 ≤ μ ∧ OAT.particles n*μ*(OAT.particles n)^16 ≤
      Real.pi/2 * (OAT.particles n)^16 * Real.sqrt (Real.sqrt (OAT.particles n)) ∧
      OAT.particles n/8 ≤ |expval X (actual μ)| ∧
      OAT.particles n * variance (axis μ) (actual μ) / (expval X (actual μ))^2 ≤
        512/Real.sqrt (OAT.particles n) := by
  let N := OAT.particles n
  have hN : 4 ≤ N := by dsimp [N,OAT.particles]; exact_mod_cast (show 4 ≤ n+2 by omega)
  have hp : 0 < N := by linarith
  obtain ⟨μ,hμ,ht,hC,hW⟩ := OAT.scalable_with_contrast n hn
  change N*μ ≤ Real.pi/2 * Real.sqrt (Real.sqrt N) at ht
  have hroot : Real.sqrt (Real.sqrt N) ≤ N := by
    have h1 : 1 ≤ Real.sqrt N := (Real.le_sqrt (by norm_num) hp.le).2 (by linarith)
    have hsmall (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x)]⟩
    exact (hsmall _ h1).trans (hsmall N (by linarith))
  have htime : N*μ ≤ 2*N := ht.trans (mul_le_mul
    (by linarith [Real.pi_lt_four] : Real.pi/2 ≤ 2) hroot (Real.sqrt_nonneg _) (by norm_num))
  have hd := (hprotect μ hμ).trans (path_error N (N*μ) (by linarith) htime)
  obtain ⟨hi,ha⟩ := hnorm μ
  have hmean' := hmean μ
  change expval X (ideal μ) = N/2*(OAT.oneTrace (n+1) μ OAT.X).re at hmean'
  have hsignal : N/4 ≤ |expval X (ideal μ)| := by
    rw [hmean',abs_mul,abs_of_pos (by positivity : 0 < N/2)]
    have hc : 1/2 ≤ |(OAT.oneTrace (n+1) μ OAT.X).re| := by
      apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1
      rw [sq_abs]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hp.le]
  have hmsq : 0 < (expval X (ideal μ))^2 := by
    rw [←sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le (by positivity) hsignal)
  have hvs := (hwit μ hmsq.ne').le.trans hW
  have hsub : (expval X (ideal μ))^2 ≤ (N/2)^2 := by
    rw [←sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
    exact (abs_expval_le X _ hi).trans xbound
  have hv : variance (axis μ) (ideal μ) ≤ 6*Real.sqrt N := by
    have hz := (div_le_div_iff₀ hmsq (Real.sqrt_pos.2 hp)).1 hvs
    have he : N = (Real.sqrt N)^2 := (Real.sq_sqrt hp.le).symm
    change N*variance (axis μ) (ideal μ)*Real.sqrt N ≤ _ at hz
    have hx : N*(variance (axis μ) (ideal μ)*Real.sqrt N) ≤ N*(6*N) := by
      nlinarith only [hz,hsub]
    have hy := le_of_mul_le_mul_left hx hp
    apply le_of_mul_le_mul_right (a := Real.sqrt N) _ (Real.sqrt_pos.2 hp)
    nlinarith only [hy,he]
  refine ⟨μ,hμ,?_,stable_witness (axis μ) X (ideal μ) (actual μ) N hN hi ha
    (abound μ) xbound hd hsignal hv⟩
  change (N*μ)*N^16 ≤ (Real.pi/2)*N^16*Real.sqrt (Real.sqrt N)
  nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ N^16 by positivity)]

end Squeezing.Robust
