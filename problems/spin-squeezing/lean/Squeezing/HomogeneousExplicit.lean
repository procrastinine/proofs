module

public import Squeezing.HomogeneousTranscendental
public import Squeezing.HomogeneousExponential

@[expose] public section

/-!
# Explicit exponentially decaying interactions at all sizes
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphEnergy.Torus
namespace Images

variable {N d L : ℕ} {J Jz x : ℝ} {K : Op N}

theorem half_number : (2:ℂ)⁻¹ ∈ numbers := numbers.inv_mem (by norm_num)

theorem denominator_poly (d L : ℕ) : Poly (fun x => (denominator d L x:ℂ)) := by
  simp only [denominator,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,div_eq_mul_inv]
  exact Poly.parameter.mul
    ((((Poly.constant numbers.one_mem).sub (Poly.parameter.pow L)).mul
      (Poly.constant half_number)).pow d)

theorem numerator_poly (e : Fin N ≃ Point d L) (i j : Fin N) :
    Poly (fun x => (numerator e x i j:ℂ)) := by
  by_cases h : i = j
  · simp only [numerator,Matrix.of_apply,ite_eq_left h,Complex.ofReal_zero]
    exact Poly.constant numbers.zero_mem
  simp only [numerator,Matrix.of_apply,ite_eq_right h,Complex.ofReal_prod,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_ofNat,div_eq_mul_inv]
  apply Poly.prod
  intro a
  exact ((Poly.parameter.pow _).add (Poly.parameter.pow _)).mul (Poly.constant half_number)

theorem polynomial (e : Fin N ≃ Point d L) (hk : Computational K)
    (hj : (J:ℂ) ∈ numbers) (hz : (Jz:ℂ) ∈ numbers) :
    Pencil (fun x => background K J Jz (denominator d L x) (numerator e x)) := by
  have h {c : ℝ} (hc : (c:ℂ) ∈ numbers) (i j : Fin N) :
      Poly (fun t => ((c • numerator e t) i j:ℂ)) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    exact (Poly.constant hc).mul (numerator_poly e i j)
  exact (Pencil.scale (denominator_poly d L) (Pencil.constant hk)).plus
    (bonds_polynomial (h hj) (h hz))

variable [NeZero L]

theorem explicit_twists (e : Fin N ≃ Point d L) (hd : 0 < d)
    (hk : SpinHamiltonian K) (ha : Computational K) (hs : Separates J Jz)
    (hj : (J:ℂ) ∈ numbers) (hz : (Jz:ℂ) ∈ numbers)
    (hx : Transcendental ℤ x) (hi : x ∈ Set.Ioo (0:ℝ) 1) :
    Twists (perturb e K J Jz x) := by
  have h1 : denominator d L 1 = 0 := by simp [denominator,zero_pow hd.ne']
  apply affine_twists (hk.plus (bonds_physical _ _))
    (recover K J Jz (numerator e x) (denominator_pos d L hi).ne')
  apply (polynomial e ha hj hz).twists hx (background_physical hk _ _ _ _) (y:=1)
    (background_physical hk _ _ _ _)
  rw [h1,at_one]
  exact background_twists K hs

theorem explicit_late (hd : 0 < d) {K : ∀ k, Op (extra d k+2)}
    (hk : ∀ k, SpinHamiltonian (K k)) (ha : ∀ k, Computational (K k)) (hs : Separates J Jz)
    (hj : (J:ℂ) ∈ numbers) (hz : (Jz:ℂ) ∈ numbers)
    (hx : Transcendental ℤ x) (hi : x ∈ Set.Ioo (0:ℝ) 1) :
    LateGain (fun k => perturb (label hd k) (K k) J Jz x) :=
  optimum (extra_top hd) (fun k => explicit_twists _ hd (hk k) (ha k) hs hj hz hx hi)

theorem liouville_interval {m : ℕ} (hm : 4 ≤ m) : liouvilleNumber m ∈ Set.Ioo (0:ℝ) 1 := by
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) < m := by linarith
  rw [←LiouvilleNumber.partialSum_add_remainder h1 0]
  have hp := LiouvilleNumber.remainder_pos h1 0
  have h := LiouvilleNumber.remainder_lt' 0 h1
  norm_num [LiouvilleNumber.partialSum] at h ⊢
  have h0 : 0 < (m:ℝ) := by linarith
  have hb : (m:ℝ)⁻¹ ≤ 1/4 := by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h4
  have h2 : (1-(m:ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have h3 : (1-(m:ℝ)⁻¹)⁻¹*(m:ℝ)⁻¹ ≤ 2*(1/4) := by gcongr
  constructor <;> linarith [inv_pos.mpr h0]

theorem liouville_tail (hd : 0 < d) {K : ∀ k, Op (extra d k+2)}
    (hk : ∀ k, SpinHamiltonian (K k)) (ha : ∀ k, Computational (K k)) {m : ℕ} (hm : 4 ≤ m)
    (hz : Jz ≠ 0) (hc : (Jz:ℂ) ∈ numbers) :
    LateGain (fun k => perturb (label hd k) (K k) 0 Jz (liouvilleNumber m)) :=
  explicit_late hd hk ha (Or.inl ⟨rfl,hz⟩) (by simp) hc
    (transcendental_liouvilleNumber (by omega : 2 ≤ m)) (liouville_interval hm)


theorem sqrt_two : ((Real.sqrt 2:ℝ):ℂ) ∈ numbers := by
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  apply mem_algebraicClosure_iff.mp
  norm_num

/-- One fixed interaction at all system sizes. Its two parameters can be
taken arbitrarily near nearest-neighbor planar exchange. -/
theorem liouville_xxz (hd : 0 < d) {m M : ℕ} (hm : 4 ≤ m) (hM : 0 < M) :
    LateGain (fun k => GraphDynamics.xxz 0 1 (-(Real.sqrt 2/M))
      (kernel (label hd k) (liouvilleNumber m))) := by
  have hi : Separates 1 (-(Real.sqrt 2/M)) := Or.inr (by
    rw [div_one]
    exact (irrational_sqrt_two.div_natCast hM.ne').neg)
  have hz : ((-(Real.sqrt 2/M):ℝ):ℂ) ∈ numbers := by
    push_cast
    exact numbers.neg_mem (numbers.div_mem sqrt_two (numbers.natCast_mem _))
  have hk (k : ℕ) : SpinHamiltonian (0:Op (extra d k+2)) :=
    ⟨by intro v w; simp,Commute.zero_left _⟩
  have ha (k : ℕ) : Computational (0:Op (extra d k+2)) := fun _ _ => by simp
  have hh := explicit_late hd hk ha hi (by simp) hz
    (transcendental_liouvilleNumber (by omega : 2 ≤ m)) (liouville_interval hm)
  simpa only [perturb,zero_add,bonds_eq] using hh

end Images

end Squeezing.Homogeneous
