module

public import Squeezing.RadiusSandwich
public import Squeezing.DiffuseBasis

@[expose] public section

/-!
# Excitation support of a quadratic spin Hamiltonian
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open HybridProduct ThermalQuench
variable {u v : Space N} {k l : ℝ}

/-- Number of negative signs in an x-basis label. -/
def level (b : Config N) := ∑ i, ((1-sgn (b i))/2)

/-- The vector is supported on x-basis configurations of weight at most `k`. -/
def Low (k : ℝ) (v : Space N) := ∀ b : Config N, k < level b → ⟪ket b,v⟫_ℂ = 0

theorem level_nn (b : Config N) : 0 ≤ level b := by
  apply Finset.sum_nonneg
  intro i _
  cases h : b i <;> norm_num [sgn]

theorem level_flip (b : Config N) (i : Fin N) : level b ≤ level (flip i b) + 1 := by
  rw [level,level,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (1-sgn (flip i b j))/2) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (1-sgn (flip i b j))/2) =
      ∑ j ∈ Finset.univ.erase i, (1-sgn (b j))/2 :=
    Finset.sum_congr rfl fun j hj => by simp [ChainOperators.flip,Finset.ne_of_mem_erase hj]
  rw [he]
  cases h : b i <;> simp [ChainOperators.flip,h,sgn]
  linarith

theorem occ_ket (b : Config N) (i : Fin N) :
    occ i (ket b) = (((1-sgn (b i))/2:ℝ):ℂ) • ket b := by
  rw [occ,sub_apply,smul_apply,one_apply_eq_self,site,smul_apply,MeanField.x_ket]
  push_cast
  module

theorem number_ket (b : Config N) : number N (ket b) = (level b:ℂ) • ket b := by
  simp only [number,sum_apply,occ_ket,←Finset.sum_smul,level,Complex.ofReal_sum]

theorem M_ket (b : Config N) (F : ℝ) :
    M N F (ket b) = ((F + level b:ℝ):ℂ) • ket b := by
  rw [M,add_apply,smul_apply,one_apply_eq_self,number_ket,Complex.ofReal_add,add_smul]

theorem Low.mono (hv : Low k v) (h : k ≤ l) : Low l v :=
  fun b hb => hv b (h.trans_lt hb)

theorem Low.add (hu : Low k u) (hv : Low k v) : Low k (u+v) := by
  intro b hb
  rw [inner_add_right,hu b hb,hv b hb,add_zero]

theorem Low.sub (hu : Low k u) (hv : Low k v) : Low k (u-v) := by
  intro b hb
  rw [inner_sub_right,hu b hb,hv b hb,sub_zero]

theorem Low.smul (hv : Low k v) (z : ℂ) : Low k (z • v) := by
  intro b hb
  rw [inner_smul_right,hv b hb,mul_zero]

theorem Low.sum {ι : Type} [Fintype ι] {f : ι → Space N} (h : ∀ i, Low k (f i)) :
    Low k (∑ i, f i) := by
  intro b hb
  rw [inner_sum]
  exact Finset.sum_eq_zero fun i _ => h i b hb

theorem Low.x (hv : Low k v) (i : Fin N) : Low k (site X i v) := by
  intro b hb
  rw [move (x_axis.site_star _),site,smul_apply,MeanField.x_ket,inner_smul_left,
    inner_smul_left,hv b hb,mul_zero,mul_zero]

theorem Low.jx_apply (hv : Low k v) : Low k (jx N v) := by
  rw [x_halfSpin,site_sum,sum_apply]
  exact Low.sum hv.x

theorem Low.z (hv : Low k v) (i : Fin N) : Low (k+1) (site Z i v) := by
  intro b hb
  have hh : k < level (flip i b) := by linarith only [level_flip b i,hb]
  rw [move (z_axis.site_star _),site,smul_apply,DiffuseSpin.z_flips,
    inner_smul_left,hv _ hh,mul_zero]

theorem Low.y (hv : Low k v) (i : Fin N) : Low (k+1) (site Y i v) := by
  have he : site Y i = Complex.I • (jx N * site Z i - site Z i * jx N) := by
    rw [(site_relations i).xz,smul_neg,smul_smul,Complex.I_mul_I]
    module
  rw [he,smul_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  exact ((hv.z i).jx_apply.sub (hv.jx_apply.z i)).smul _

theorem Low.site_apply (hv : Low k v) (hs : Axis S) (i : Fin N) :
    Low (k+1) (site S i v) := by
  rcases hs with rfl | rfl | rfl
  · exact (hv.x i).mono (by linarith)
  · exact hv.y i
  · exact hv.z i

theorem Low.component_apply (hv : Low k v) (hs : Axis S) (W : Mat N) :
    Low (k+2) (component S W v) := by
  simp only [component,sum_apply,smul_apply,mul_apply_eq_comp]
  rw [show k+2 = (k+1)+1 by ring]
  exact Low.sum fun i => Low.sum fun j => ((hv.site_apply hs j).site_apply hs i).smul _

theorem Low.G_apply (hv : Low k v) (W : Mat N) (Δ F : ℝ) :
    Low (k+2) (G W Δ F v) := by
  simp only [G,H,GraphDynamics.xxz,V,add_apply,sub_apply,smul_apply,zero_apply,one_apply_eq_self]
  have h0 : Low (k+2) (0:Space N) := fun _ _ => inner_zero_right _
  exact (h0.sub ((((hv.component_apply x_axis _).add
    (hv.component_apply y_axis _)).add (hv.component_apply z_axis _)).smul _)).add
    ((hv.mono (show k ≤ k+2 by linarith)).smul _)

theorem number_plus (N : ℕ) : number N (plusX N) = 0 := by
  rw [number_eq,sub_apply,smul_apply,one_apply_eq_self,jx_plusX]
  push_cast
  rw [sub_self]

theorem low_plus (N : ℕ) : Low 0 (plusX N) := by
  intro b hb
  have he := move (number_star N) (ket b) (plusX N)
  rw [number_plus,number_ket,inner_zero_right,inner_smul_left,Complex.conj_ofReal] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Complex.ofReal_ne_zero.mpr hb.ne')

theorem Low.M_norm (hv : Low k v) (hf : 0 ≤ F) (hk : 0 ≤ k) :
    ‖M N F v‖ ≤ (F+k) * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←DiffuseSpin.ket_parseval (M N F v),←DiffuseSpin.ket_parseval v,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [move (M_star _ _),M_ket,inner_smul_left,Complex.conj_ofReal,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hf (level_nn b)),mul_pow]
  rcases le_or_gt (level b) k with h|h
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hf (level_nn b)) (by gcongr) 2) (sq_nonneg _)
  · simp [hv _ h]

end Squeezing.Radius
