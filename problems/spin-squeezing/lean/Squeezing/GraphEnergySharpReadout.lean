module

public import Squeezing.GraphEnergySharpWindow
public import Squeezing.GraphEnergySharpPenalty
public import Squeezing.VelocityBlocks

@[expose] public section

/-!
# An approximate spectral measurement of a Hermitian matrix

The measured observable and its square are preserved exactly. The mean
squared error of the integer readout is at most one at every input state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {σ U A : Op N} {v : Space N} {x : ℝ}

def deviation (U : Op N) (a : ℝ) := U*U - line U a

theorem deviation_symm (h : U.toLinearMap.IsSymmetric) (a : ℝ) :
    (deviation U a).toLinearMap.IsSymmetric := by
  have hh : (U*U).toLinearMap.IsSymmetric := fun v w =>
    (h (U v) w).trans (h v (U w))
  exact hh.sub (line_symm h a)

theorem deviation_eigen (h : U v = (x:ℂ) • v) (a : ℝ) :
    deviation U a v = (((x-a)^2:ℝ):ℂ) • v := by
  rw [deviation,line,sub_apply,sub_apply,smul_apply,smul_apply,one_apply_eq_self,
    mul_apply_eq_comp,h,map_smul,h]
  push_cast
  module

theorem deviation_mean (d : Density σ) (U : Op N) (a : ℝ) :
    mean σ (deviation U a) = cov σ U U + (mean σ U - a)^2 := by
  rw [deviation,mean_sub,line_mean d,cov]
  ring

theorem deviation_exact (d : Density σ) (U : Op N) :
    mean σ (deviation U (mean σ U)) = cov σ U U := by
  rw [deviation_mean d,sub_self]
  ring

theorem cov_self_nonneg (d : Density σ) (h : U.toLinearMap.IsSymmetric) : 0 ≤ cov σ U U := by
  obtain ⟨b,E,he⟩ := eigenbasis U h
  rw [←deviation_exact d,Density.mean_eigen b (fun i => deviation_eigen (he i) _)]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg _) (sq_nonneg _)

theorem basis_ext {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Space N))
    {T R : Op N} (h : ∀ i, T (b i) = R (b i)) : T = R := by
  apply ContinuousLinearMap.ext
  intro w
  rw [←b.sum_repr w,map_sum,map_sum]
  simp only [map_smul,h]

/-- An orthonormal eigenbasis, with real eigenvalues. -/
structure Readout (U : Op N) where
  b : OrthonormalBasis (Fin (2^N)) ℂ (Space N)
  e : Fin (2^N) → ℝ
  eigen : ∀ i, U (b i) = (e i:ℂ) • b i
  symmetric : U.toLinearMap.IsSymmetric

namespace Readout
variable (r : Readout U)

def record := Finset.univ.biUnion fun i => grid (r.e i)

theorem covered (i) : grid (r.e i) ⊆ r.record := fun _ hn =>
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hn⟩

def P (n : r.record) := Velocity.spectral r.b (fun i => window n (r.e i))

theorem level (n : r.record) (i) : r.P n (r.b i) = (window n (r.e i):ℂ) • r.b i :=
  Velocity.spectral_level _ _ _

theorem complete : Measurement r.P := by
  refine ⟨fun n v w => (Velocity.spectral_move _ _ _ _).symm,?_⟩
  apply basis_ext r.b
  intro i
  simp only [sum_apply,mul_apply_eq_comp,r.level,map_smul,smul_smul]
  simp only [←sq,
    ←Complex.ofReal_pow,←Finset.sum_smul,←Complex.ofReal_sum,one_apply_eq_self]
  rw [←Finset.sum_subtype r.record (fun _ => Iff.rfl) (fun n => window n (r.e i)^2),
    window_partition (r.covered i),Complex.ofReal_one,one_smul]

theorem compress_level {T : ℤ → Op N} {f : ℤ → ℝ} {i : Fin (2^N)}
    (h : ∀ n, T n (r.b i) = (f n:ℂ) • r.b i) :
    compress r.P (fun n => T n) (r.b i) =
      ((∑ n ∈ r.record, window n (r.e i)^2 * f n : ℝ):ℂ) • r.b i := by
  rw [Finset.sum_subtype r.record (fun _ => Iff.rfl)
    (fun n => window n (r.e i)^2 * f n),Complex.ofReal_sum,Finset.sum_smul,
    compress,sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,r.level,map_smul,h,map_smul,map_smul,r.level]
  push_cast
  module

theorem preserve {T : Op N} {f : Fin (2^N) → ℝ}
    (h : ∀ i, T (r.b i) = (f i:ℂ) • r.b i) : channel r.P T = T := by
  apply basis_ext r.b
  intro i
  rw [channel,r.compress_level (T:=fun _ => T) (f:=fun _ => f i) (fun _ => h i),
    ←Finset.sum_mul,window_partition (r.covered _),one_mul,h]

theorem preserve_deviation (a : ℝ) :
    channel r.P (deviation U a) = deviation U a :=
  r.preserve fun i => deviation_eigen (r.eigen i) a

theorem error (d : Density σ) :
    mean σ (compress r.P (fun n => deviation U n.val)) ≤ 1 := by
  rw [Density.mean_eigen r.b (fun i => r.compress_level
    (T:=fun n => deviation U n) (fun n => deviation_eigen (r.eigen i) n))]
  apply le_trans _ (d.trace_in r.b).le
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (d.nonneg _) (window_error (r.covered i))

theorem moment (d : Density σ) (a : ℝ) :
    mean σ (compress r.P (fun n => penalty N a n)) ≤
      2 + 2*mean σ (deviation U a) := by
  have hh (n : ℤ) (i) : penalty N a n (r.b i) = ((((n:ℝ)-a)^2:ℝ):ℂ) • r.b i := rfl
  rw [Density.mean_eigen r.b (fun i => r.compress_level (T:=penalty N a) (fun n => hh n i)),
    Density.mean_eigen r.b (fun i => deviation_eigen (r.eigen i) a)]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (window_moment (r.covered i) a) (d.nonneg (r.b i))
  simp only [mul_add,mul_left_comm (expval σ _) 2,Finset.sum_add_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,d.trace_in] at ht
  linarith only [ht]

end Readout

end Squeezing.GraphEnergy.Sharp
