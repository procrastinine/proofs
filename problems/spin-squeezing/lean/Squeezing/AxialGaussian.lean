module

public import Squeezing.AxialThermal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Gaussian domination of the axial charge

For a fixed residual log weight $u$ write $Z(b)$ for the partition
function with the added penalty $b m^2$. The second-moment inequality
says that $b e^{b/2} Z(b)^2$ is increasing. Comparing it at two positive
values of $b$ gives a bound on all exponential moments of the charge
squared below the original penalty.
-/

noncomputable section
namespace Squeezing.Axial

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

def partition (m u : ι → ℝ) (v : ℝ) := ∑ i, Real.exp (u i - v*m i^2)

def weightedSquare (m u : ι → ℝ) (v : ℝ) := ∑ i, Real.exp (u i - v*m i^2) * m i^2

theorem partition_deriv (m u : ι → ℝ) (v : ℝ) :
    HasDerivAt (partition m u) (-weightedSquare m u v) v := by
  unfold partition weightedSquare
  rw [←Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul, mul_neg] using
    (((hasDerivAt_id' v).mul_const (m i^2)).const_sub (u i)).exp

theorem partition_pos [Nonempty ι] (m u : ι → ℝ) (v : ℝ) :
    0 < partition m u v :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

variable {m u : ι → ℝ} {s : Steps m} [Nonempty ι]

theorem Inward.monotone_partition (h : Inward s u)
    (hm : ∀ i, m i = 0 ∨ 1/2 ≤ |m i|) :
    MonotoneOn (fun v => v * Real.exp (v/2) * partition m u v ^ 2) (Set.Ioi 0) := by
  let d (v : ℝ) := Real.exp (v/2) * partition m u v *
    ((1+v/2) * partition m u v - 2*v*weightedSquare m u v)
  have hd (v : ℝ) : HasDerivAt
      (fun t => t * Real.exp (t/2) * partition m u t ^ 2) (d v) v := by
    have hv := hasDerivAt_id' v
    convert! (hv.mul (hv.div_const 2).exp).mul ((partition_deriv m u v).pow 2) using 1
    dsimp [d]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) ?_
  intro v hv
  have hv' : 0 < v := Set.mem_Ioi.mp (interior_subset hv)
  have hZ := partition_pos m u v
  have hb : weightedSquare m u v / partition m u v ≤ 1/(2*v) + 1/4 :=
    h.moment hm v hv'
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hZ).mp hb)
    (show 0 ≤ 2*v by positivity)
  apply mul_nonneg (mul_nonneg (Real.exp_pos _).le hZ.le)
  apply sub_nonneg.mpr
  apply h₁.trans
  apply le_of_eq
  field_simp
  ring

/-- Gaussian domination of the square, with a correction for the two
central half-integer charges. -/
theorem Inward.square_mgf (h : Inward s u)
    (hm : ∀ i, m i = 0 ∨ 1/2 ≤ |m i|) (b t : ℝ)
    (ht : 0 ≤ t) (htb : t < b) :
    (∑ i, Real.exp (u i - b*m i^2) * Real.exp (t*m i^2)) /
      (∑ i, Real.exp (u i - b*m i^2)) ≤ Real.sqrt (b/(b-t)) * Real.exp (t/4) := by
  have hb := ht.trans_lt htb
  have hbt := sub_pos.mpr htb
  have hz := partition_pos m u b
  have he (i : ι) : Real.exp (u i-b*m i^2) * Real.exp (t*m i^2) =
      Real.exp (u i-(b-t)*m i^2) := by rw [←Real.exp_add]; congr 1; ring
  simp_rw [he]
  change partition m u (b-t) / partition m u b ≤ _
  have h₁ : (b-t)*Real.exp ((b-t)/2)*partition m u (b-t)^2 ≤
      b*Real.exp (b/2)*partition m u b^2 :=
    h.monotone_partition hm (Set.mem_Ioi.mpr hbt) (Set.mem_Ioi.mpr hb) (by linarith)
  have h₂ : Real.exp (b/2) = Real.exp ((b-t)/2)*Real.exp (t/4)^2 := by
    rw [pow_two,← Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [h₂] at h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  apply (mul_le_mul_iff_right₀ (Real.exp_pos ((b-t)/2))).mp
  linarith


variable {E r : ι → ℝ}

/-- Uniform square-exponential bound in every spin representation. -/
theorem Entries.confining_mgf (d : Entries E m r) (F : ℝ → ℝ)
    (a β t : ℝ) (hβ : 0 < β) (hf : Confining F a) (ht : 0 ≤ t) (htb : t < β*a) :
    (∑ i, Real.exp (-β*(E i+F (m i)))*Real.exp (t*m i^2)) /
      (∑ i, Real.exp (-β*(E i+F (m i)))) ≤
      Real.sqrt (β*a/(β*a-t)) * Real.exp (t/4) := by
  have h := (d.inward F a β hβ hf).square_mgf d.charge_gap _ t ht htb
  simpa only [add_sub_cancel_right] using h

variable {N : ℕ}

/-- Arbitrary isotropic interactions can be included in the Hamiltonian.
The cost of a positive quadratic tilt is independent of their strength. -/
theorem confining_mgf (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (F : ℝ → ℝ) (a β t : ℝ)
    (hβ : 0 < β) (hf : Confining F a) (ht : 0 ≤ t) (htb : t < β*a) :
    gibbs (K + profile N F) (profile N (fun m => Real.exp (t*m^2))) β ≤
      Real.sqrt (β*a/(β*a-t)) * Real.exp (t/4) := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,E,m,r,hE,hm,_,⟨d⟩⟩ := (spin_ladder N).spectrum hd hk hz
    (hx.add_right (commute_scalar hy.symm _).symm)
  rw [profile_gibbs B E m hE hm F _ β]
  exact d.confining_mgf F a β t hβ hf ht htb

/-- A bounded perturbation of a confining potential multiplies the bound
by at most the exponential of the thermal energy difference. -/
theorem perturbed_mgf (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (F G : ℝ → ℝ) (a β C t : ℝ)
    (hβ : 0 < β) (hg : Confining G a)
    (hfg : ∀ x, F x ≤ G x ∧ G x ≤ F x + C) (ht : 0 ≤ t) (htb : t < β*a) :
    gibbs (K + profile N F) (profile N (fun m => Real.exp (t*m^2))) β ≤
      Real.exp (β*C) * (Real.sqrt (β*a/(β*a-t)) * Real.exp (t/4)) := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,E,m,r,hE,hm,_,⟨d⟩⟩ := (spin_ladder N).spectrum hd hk hz
    (hx.add_right (commute_scalar hy.symm _).symm)
  rw [profile_gibbs B E m hE hm F _ β]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (d.confining_mgf G a β t hβ hg ht htb) (Real.exp_pos _).le)
  apply mean_compare _ _ _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => (Real.exp_pos _).le)
  intro i
  obtain ⟨h₁,h₂⟩ := hfg (m i)
  rw [←Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith),Real.exp_le_exp.mpr (by nlinarith)⟩

end Squeezing.Axial
