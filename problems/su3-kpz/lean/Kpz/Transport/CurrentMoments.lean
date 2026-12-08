import Kpz.Fibre.SwapDynamics
import Kpz.Fibre.SwapPackage
import Kpz.Inputs.Fourier

/-! lem:current-moments (i) for every bond: positive even moments of a local spectral measure are
squared norms of the fibres of the corresponding local Liouvillian powers, so
`∫ |ω|^{2n} dI_k ≤ (2+2n) ((2M)^n (n+2)!/2 √ι)²` for every Hermitian nearest-neighbour bond `η` with
bound `M` conserving `q` (`Bond.current_even_moment_bound`); the permutation chain is the case
`M = 1`, `ι = 2` (`current_even_moment_bound`). -/

noncomputable section
open Matrix Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Kpz.Setting.Bond

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d]

variable (η : Kpz.Setting.Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

lemma Kfun_mem_L0_of_local {B : Hs d} (hB : B ∈ Loc d) : η.Kfun B ∈ L0 d := by
  refine ⟨η.Kfun_mem_Loc hB, ?_⟩
  change ((η.Kfun B : Hs d) : Word d → ℂ) 0 = 0
  obtain ⟨N, hN⟩ := hB
  rw [η.Kfun_eq hN (b := -(N:ℤ)-1) (L := 2*N+1+2) (by omega) (by push_cast; omega), η.KΛ_eq_emb]
  rw [← Kpz.Rows.wd_zero (-(N:ℤ)-1) (2*N+1+2), emb_apply_wd, cf, Fv_zero, conjTranspose_one, Matrix.one_mul,
    trace_sub, trace_mul_comm, sub_self, mul_zero]

/-- Multiplication of the scalar spectral measure by ω² applies the microscopic
Liouvillian to the vector on each side. -/
theorem muB_withDensity_sq {B : Hs d} (hB : B ∈ L0 d) (k : ℝ) :
    (η.muB B k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = η.muB (η.Kfun B) k := by
  have hK := η.Kfun_mem_L0_of_local hB.1
  have h1 : ∀ t, HasDerivAt (charFun (η.muB B k)) (Complex.I * η.phi B (η.Kfun B) k t) t := by
    intro t
    rw [show charFun (η.muB B k) = η.phi B B k from funext (η.charFun_muB hB k)]
    exact η.hasDerivAt_phi_right hB hB.1 k t
  have h2 := fun t => (η.hasDerivAt_phi_left hB hK hK.1 k t).const_mul Complex.I
  have hv (t : ℝ) : Complex.I * (Complex.I * η.phi (η.Kfun B) (η.Kfun B) k t) =
      - charFun (η.muB (η.Kfun B) k) t := by
    rw [η.charFun_muB hK, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  obtain ⟨hfin, hchar⟩ := charFun_withDensity_sq (μ := η.muB B k) h1 h2
    (fun t => by rw [hv, norm_neg]; exact norm_charFun_le t)
  letI := isFiniteMeasure_withDensity hfin
  apply Measure.ext_of_charFun
  funext t
  rw [hchar, hv, neg_neg]

private def momentWeight (n : ℕ) (ω : ℝ) := ENNReal.ofReal (|ω| ^ (2*n))

private lemma Kloc_pow_H0 (B : Loc d) (hB : (B : Hs d) ∈ H0) (n : ℕ) :
    (((η.Kloc ^ n) B : Loc d) : Hs d) ∈ H0 := by
  cases n with
  | zero => simpa using hB
  | succ n =>
    rw [pow_succ', Module.End.mul_apply, η.Kloc_coe]
    exact (η.Kfun_mem_L0_of_local ((η.Kloc ^ n) B).2).2

lemma muB_withDensity_moment (B : Loc d) (hB : (B : Hs d) ∈ H0) (k : ℝ) (n : ℕ) :
    (η.muB (B : Hs d) k).withDensity (momentWeight n) = η.muB (((η.Kloc ^ n) B : Loc d) : Hs d) k := by
  induction n with
  | zero =>
    have e : momentWeight 0 = 1 := by funext ω; simp [momentWeight]
    rw [e, withDensity_one]; simp
  | succ n ih =>
    have e : momentWeight (n+1) = momentWeight n * (fun ω : ℝ => ENNReal.ofReal (ω^2)) := by
      funext ω
      change momentWeight (n+1) ω = momentWeight n ω * ENNReal.ofReal (ω^2)
      rw [momentWeight, Nat.mul_succ, pow_add, sq_abs, ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [e, withDensity_mul _ (f := momentWeight n) (g := fun ω : ℝ => ENNReal.ofReal (ω^2)) (by unfold momentWeight; fun_prop) (by fun_prop), ih,
      η.muB_withDensity_sq ⟨((η.Kloc^n) B).2, η.Kloc_pow_H0 B hB n⟩, pow_succ', Module.End.mul_apply, η.Kloc_coe]

/-- The mass of the local spectral measure is the squared norm of its Fourier fibre. -/
lemma muB_mass_fibre {B : Hs d} {a : ℤ} {r : ℕ} (hB : B ∈ HL (Iv a r)) (h0 : B ∈ H0) (k : ℝ) :
    (η.muB B k).real univ = ‖fib k B‖ ^ 2 := by
  have hLoc := mem_Loc_of_mem hB
  have hf : HasFib k B ((fibK k B : Kf d) : Hs d) := hasFib_local k hB h0
  have h := (η.muB_real_univ ⟨hLoc, h0⟩ k).trans (η.inner_Uf ⟨hLoc, h0⟩ hLoc hf hf 0).symm
  rw [η.Uf_zero, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fibK k B)] at h
  change (η.muB B k).real univ = ‖fibK k B‖ ^ 2
  change (((η.muB B k).real univ : ℝ) : ℂ) = (‖fibK k B‖ : ℂ) ^ 2 at h
  exact_mod_cast h

/-- The constant of lem:current-moments (i): `(2+2n) ((2M)^n (n+2)!/2 √ι)²`. -/
def momentConst (M ι : ℝ) (n : ℕ) : ℝ :=
  ((2+2*n : ℕ) : ℝ) * ((2 * M) ^ n * (((2+n).factorial : ℝ) / 2) * Real.sqrt ι)^2

/-- **lem:current-moments (i) for every bond**: `∫ |ω|^{2n} dI_k ≤ momentConst M ι n` for every
`k`, where `M` is the bound of the bond and `ι = ‖𝗑‖²`. -/
theorem current_even_moment_bound (hc : η.Conserves q) (hH : qᴴ = q) (hq0 : q ≠ 0) (n : ℕ) (k : ℝ) :
    Integrable (fun ω : ℝ => |ω| ^ (2*n)) (η.Ik q k) ∧
      (∫ ω : ℝ, |ω| ^ (2*n) ∂(η.Ik q k)) ≤ momentConst η.M (η.iota q) n := by
  let B : Loc d := ⟨η.xv q, (η.xv_mem_L0 hc).1⟩
  let v : Hs d := ((η.Kloc ^ n) B : Loc d)
  have hloc := (η.Kloc_pow_eq (-(n:ℤ)) (2 + 2*n) n 0 2 B η.xv_mem (by omega) (by push_cast; omega)).2
  have h0 := η.Kloc_pow_H0 B (η.xv_mem_L0 hc).2 n
  have he : ∫⁻ ω, momentWeight n ω ∂(η.muB (η.xv q) k) = η.muB v k univ := by
    have := congrArg (fun m : Measure ℝ => m univ) (η.muB_withDensity_moment B (η.xv_mem_L0 hc).2 k n)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hi := integrable_toReal_of_lintegral_ne_top (μ := η.muB (η.xv q) k)
    (show AEMeasurable (momentWeight n) (η.muB (η.xv q) k) by unfold momentWeight; fun_prop)
    (he ▸ measure_ne_top _ _)
  have hnon (ω : ℝ) : 0 ≤ |ω| ^ (2*n) := by positivity
  have hint : Integrable (fun ω : ℝ => |ω|^(2*n)) (η.muB (η.xv q) k) := by
    simpa only [momentWeight, ENNReal.toReal_ofReal (hnon _)] using hi
  refine ⟨hint, ?_⟩
  have hmass : (∫ ω : ℝ, |ω|^(2*n) ∂(η.muB (η.xv q) k)) = (η.muB v k).real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnon) hint.aestronglyMeasurable]
    exact congrArg ENNReal.toReal he
  have hnorm := η.norm_Kloc_pow_le B η.xv_mem n
  change ‖v‖ ≤ (2 * η.M) ^ n * (((2+n).factorial : ℝ) / (2:ℕ).factorial) * ‖η.xv q‖ at hnorm
  have hx : ‖η.xv q‖ = Real.sqrt (η.iota q) := by
    rw [← η.norm_xv_sq hH hq0, Real.sqrt_sq (norm_nonneg _)]
  rw [hx] at hnorm
  show (∫ ω : ℝ, |ω|^(2*n) ∂(η.muB (η.xv q) k)) ≤ _
  rw [hmass, η.muB_mass_fibre hloc h0 k]
  exact (norm_fib_sq_le k hloc h0).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg v) (by simpa only [Nat.factorial_two, Nat.cast_ofNat] using hnorm) 2)
    (by positivity))

end Kpz.Setting.Bond

namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d]

/-- **lem:current-moments (i)** for the permutation chain: the moment bound uniform in the
wavevector and in the normalized charge (`M = 1`, `ι = 2`). -/
theorem current_even_moment_bound (n : ℕ) :
    ∃ C : ℝ, ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      Integrable (fun ω : ℝ => |ω| ^ (2*n)) (Ik q k) ∧
        (∫ ω : ℝ, |ω| ^ (2*n) ∂(Ik q k)) ≤ C := by
  refine ⟨Bond.momentConst 1 2 n, fun q hH hq0 hq k => ?_⟩
  have h := Bond.current_even_moment_bound (swapBond d) (swap_conserves q) hH hq0 n k
  rwa [swapBond_M, iota_swap hH hq0 hq] at h

end Kpz.Transport
