module

public import Squeezing.GraphEnergyGaussianPressure
public import Squeezing.GraphEnergyMeanLoss

@[expose] public section

/-!
# Smooth measurement of the squared spin

A two-body Hamiltonian connects only sectors at distance at most two.
On the scale N^(3/2) the difference between the squared spins of two
such sectors is of order N^(-1/2), so a cosine measurement has a bounded
energy cost at every input density matrix.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics GraphSpin GibbsSymmetry
variable {N l k : ℕ} {G ρ : Op N} {m K : ℝ}

def step (N : ℕ) := (Real.sqrt N)⁻¹

theorem step_pos (hn : 0 < N) : 0 < step N := by unfold step; positivity

theorem step_sq (N : ℕ) : step N ^ 2 = (N:ℝ)⁻¹ := by
  rw [step,inv_pow,Real.sq_sqrt (by positivity)]

theorem step_normal (hn : 0 < N) : N * step N ^ 2 = 1 := by
  rw [step_sq,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

theorem step_le (hn : 0 < N) : step N ≤ 1 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
  nlinarith only [step_normal hn,mul_le_mul_of_nonneg_right hh (sq_nonneg (step N))]

def radial (N : ℕ) (m : ℝ) : Op N :=
  ((step N / N : ℝ):ℂ) • spinError N m

def level (N l : ℕ) (m : ℝ) :=
  step N / N * (GraphSpin.value N l - (N:ℝ)^2 * m^2)

theorem radial_symm (N : ℕ) (m : ℝ) : (radial N m).toLinearMap.IsSymmetric :=
  scalar_symmetric (spinError_symm N m) _

theorem radial_level (l : ℕ) (m : ℝ) (v : Space N) :
    radial N m (P N l v) = (level N l m:ℂ) • P N l v := by
  rw [radial,smul_apply,spinError,sub_apply,smul_apply,one_apply_eq_self,P_level,
    ←sub_smul,smul_smul,level]
  push_cast
  rfl

theorem level_bound (hn : 0 < N) (hl : 2*l ≤ N) (hm : 0 ≤ m) (hm' : m < 1/2) :
    step N * |level N l m| ≤ 1 := by
  have hx := step_pos hn
  have hb : GraphSpin.value N l ≤ GraphSpin.value N 0 := by
    have hv : spin N l ≤ spin N 0 := by simp [spin]
    exact mul_le_mul hv (by gcongr) (by have := spin_nonneg hl; positivity) (spin_nonneg (by omega))
  have ht := jump_mass N hn hm' hm
  rw [jump_sum] at ht
  have hs : |GraphSpin.value N l-(N:ℝ)^2*m^2| ≤ (N:ℝ)^2 := by
    have hv := value_pos hl
    have hs := mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg m)
    exact abs_le.mpr ⟨by linarith only [hv,hb,ht], by linarith only [hv,hb,ht,hs]⟩
  rw [level,abs_mul,abs_of_pos (by positivity : 0 < step N / N)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ step N / N)) hx.le).trans
  apply le_of_eq
  rw [←mul_assoc,←mul_div_assoc,←sq,step_sq]
  field_simp

theorem supported_level {v : Space N} (h : P N l v ≠ 0) : 2*l ≤ N := by
  by_contra! hu
  exact h (by rw [P_zero hu,zero_apply])

theorem project_level (l : ℕ) (m : ℝ) (v : Space N) :
    P N l (radial N m v) = (level N l m:ℂ) • P N l v := by
  rw [radial,smul_apply,map_smul,spinError_P,smul_smul,←Complex.ofReal_mul]
  rfl

theorem record_bound (r : Readout (radial N m)) (hn : 0 < N) (hm : 0 ≤ m) (hm' : m < 1/2)
    (n : r.record) : step N * |(n.val:ℝ)| ≤ 2 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp n.property
  have hh : ∃ l, P N l (r.b i) ≠ 0 := by
    by_contra! hk
    have he : r.b i = 0 := P_ext fun l => by rw [hk,map_zero]
    exact (r.b.orthonormal.ne_zero i) he
  obtain ⟨l,hl⟩ := hh
  have ht : r.e i = level N l m := by
    have he : P N l (radial N m (r.b i)) = P N l ((r.e i:ℂ) • r.b i) := congrArg (P N l) (r.eigen i)
    rw [project_level,map_smul] at he
    exact Complex.ofReal_injective (smul_left_injective ℂ hl he.symm)
  have hk : |(n.val:ℝ)| ≤ |r.e i| + 1 := by
    simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi | hi <;> rw [hi] <;> push_cast <;>
      exact abs_le.mpr ⟨by linarith only [neg_le_abs (r.e i),Int.lt_floor_add_one (r.e i)],
        by linarith only [le_abs_self (r.e i),Int.floor_le (r.e i)]⟩
  rw [ht] at hk
  linarith only [level_bound hn (supported_level hl) hm hm',step_le hn,
    mul_le_mul_of_nonneg_left hk (step_pos hn).le]

theorem near_level (hn : 0 < N) (hl : 2*l ≤ N) (hk : 2*k ≤ N)
    (hlk : l ≤ k+2) (hkl : k ≤ l+2) (m : ℝ) :
    |level N l m-level N k m| ≤ 4*step N := by
  have ht : |(k:ℝ)-l| ≤ 2 := by
    have hx : (k:ℝ) ≤ l+2 := by exact_mod_cast hkl
    have hy : (l:ℝ) ≤ k+2 := by exact_mod_cast hlk
    exact abs_le.mpr ⟨by linarith only [hy],by linarith only [hx]⟩
  have hv : |(N:ℝ)+1-l-k| ≤ 2*N := by
    have hx : (l:ℝ)+k ≤ N := by exact_mod_cast (show l+k ≤ N by omega)
    have hy : (1:ℝ) ≤ N := by exact_mod_cast hn
    exact abs_le.mpr ⟨by linarith only [hx,hy],by linarith only [hy,Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) k]⟩
  have hh : GraphSpin.value N l - GraphSpin.value N k = ((k:ℝ)-l)*((N:ℝ)+1-l-k) := by
    unfold GraphSpin.value spin
    ring
  have hx := step_pos hn
  rw [level,level,←mul_sub,sub_sub_sub_cancel_right,hh,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < step N / N)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht hv (abs_nonneg _) (by norm_num))
    (by positivity : 0 ≤ step N / N)).trans ?_
  apply le_of_eq
  field_simp
  norm_num

theorem measured_entry (r : Readout (radial N m)) (v : Space N) (G : Op N) (l k : ℕ) :
    entry (channel r.P G) v v l k =
      (∑ n ∈ r.record, window n (level N l m)*window n (level N k m))*entry G v v l k := by
  rw [GraphDynamics.entry,Sharp.channel,compress,sum_apply,inner_sum,Complex.re_sum,
    Finset.sum_subtype r.record (fun _ => Iff.rfl)
      (fun n => window n (level N l m)*window n (level N k m)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← (r.complete.symmetric n).apply_clm,
    r.act (radial_level _ _ _),r.act (radial_level _ _ _),map_smul,re_smul_left,re_smul,
    ←mul_assoc]
  rfl

theorem measured_cost (r : Readout (radial N m)) (hn : 0 < N)
    (hb : Band 2 G) (v : Space N) :
    expval G v - expval (channel r.P G) v ≤ 640 * step N ^ 2 * ‖G‖ * ‖v‖^2 := by
  have hc : (∑ p ∈ pairs N, entry (channel r.P G) v v p.1 p.2) =
      expval (channel r.P G) v := by
    rw [sum_pairs,sum_entry]
    · rfl
    intro l k h
    have he : P N l (G (P N k v)) = 0 := DFunLike.congr_fun (hb h) v
    rw [measured_entry,GraphDynamics.entry,P_hermitian,he,inner_zero_right,
      Complex.zero_re,mul_zero]
  rw [band_form hb,←hc,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ pairs N, 128 * step N ^ 2 * |entry G v v p.1 p.2| := by
      apply Finset.sum_le_sum
      rintro ⟨l,k⟩ h
      obtain ⟨hl,hk⟩ := (Finset.mem_filter.mp h).2
      simp only [measured_entry]
      by_cases hv : P N l v = 0
      · simp [GraphDynamics.entry,hv]
      by_cases hw : P N k v = 0
      · simp [GraphDynamics.entry,hw]
      have ht := window_overlap (r.supported (radial_level _ _ _) hv)
        (r.supported (radial_level _ _ _) hw)
      have hx := pow_le_pow_left₀ (abs_nonneg _)
        (near_level hn (supported_level hv) (supported_level hw) hl hk m) 2
      rw [sq_abs,mul_pow] at hx
      apply (le_abs_self _).trans
      rw [abs_sub_comm,←sub_one_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht,hx]) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (band_abs G v) (sq_nonneg (step N))]

theorem disturbance (r : Readout (radial N m)) (hn : 0 < N)
    (hb : Band 2 G) (hg : ‖G‖ ≤ N*K) (d : Density ρ) :
    mean ρ G - mean ρ (channel r.P G) ≤ 640*K := by
  rw [d.diagonal,d.diagonal,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, d.p i * (640*K) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [←mul_sub]
      apply mul_le_mul_of_nonneg_left _ (d.p_nonneg _)
      apply (measured_cost r hn hb (d.basis i)).trans
      rw [d.basis.norm_eq_one,one_pow,mul_one]
      linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (step N)),
        congrArg (· * K) (step_normal hn)]
    _ = _ := by rw [←Finset.sum_mul,d.sum_p,one_mul]

end Squeezing.GraphEnergy.Gaussian
