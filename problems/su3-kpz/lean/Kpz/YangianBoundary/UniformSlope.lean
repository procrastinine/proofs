import Kpz.YangianEnergy.FieldLimit

/-!
# Uniform convergence of the current slope

We vary both the Gibbs Hamiltonian and the two inserted charges.
A common bound on the four local matrices gives the same geometric
error on every member of the family, since the difference quotients
only require polynomial bounds on the two remainders.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {ι : Type*} {d m : ℕ} [NeZero d] [NeZero m] {K : ℝ}

theorem field_slope_uniform {h W Y J : ι → Two d} (hK : 0 ≤ K)
    (hh : ∀ i, (h i)ᴴ = h i) (hw : ∀ i, (W i)ᴴ = W i) (hy : ∀ i, (Y i)ᴴ = Y i)
    (kh : ∀ i, ‖h i‖ ≤ K) (kw : ∀ i, ‖W i‖ ≤ K)
    (ky : ∀ i, ‖Y i‖ ≤ K) (kj : ∀ i, ‖J i‖ ≤ K)
    {g : ι → ℕ → ℝ → ℝ}
    (hg : ∀ i, ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n), g i n = fieldDrift m (h i) (W i) (Y i) (J i) 1 hn)
    (hc : ∀ i, ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n),
      Commute (hamiltonian hn (h i)) (hamiltonian hn (W i)))
    (hs : ∀ i, ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : ℝ),
      Commute (tilt (hamiltonian hn (h i)) 1 (hamiltonian hn (W i)) s) (hamiltonian hn (Y i)))
    (hz : ∀ i, ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : ℝ),
      gibbs (tilt (hamiltonian hn (h i)) 1 (hamiltonian hn (W i)) s) 1
        (hamiltonian hn (Y i)) = 0) :
    Geometric Set.univ (fun n i => deriv (g i n) 0) := by
  let f := fun n (x : ι × ℝ × ℝ) =>
    fieldMean m (h x.1) (W x.1) (Y x.1) (J x.1) 1 n x.2
  have hf : Geometric {x : ι × ℝ × ℝ | |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1} f := by
    obtain ⟨C,ρ,hC,hp,hr,he⟩ := uniform_mean d (K+K+K) (by positivity)
    let u := fun (x : ι × ℝ × ℝ) =>
      (bulkValue (openBond (fields_herm (hh x.1) (hw x.1) (hy x.1) 1 x.2))
        1 (toCfg (J x.1))).re / -(m:ℝ)
    refine Geometric.of_limit (u:=u) (C:=C*K) (by positivity) hp hr ?_
    filter_upwards [eventually_ge_atTop 12] with n hn
    let _ : NeZero n := ⟨by omega⟩
    rintro ⟨i,x⟩ ⟨hx,hy'⟩
    have hb : ‖fields (h i) (W i) (Y i) 1 x‖ ≤ K+K+K := by
      refine (tilt_norm _ _ (T:=1) (by norm_num : |(1:ℝ)| ≤ 1) hy').trans ?_
      rw [abs_one,one_mul]
      refine add_le_add ?_ (ky i)
      refine (tilt_norm (h i) (W i) (T:=1) (by norm_num : |(1:ℝ)| ≤ 1) hx).trans ?_
      rw [abs_one,one_mul]
      exact add_le_add (kh i) (kw i)
    have ht := he (fields_herm (hh i) (hw i) (hy i) 1 x) hb (J i) (by omega : 4 ≤ n) hn 0
    simp only [f,u,fieldMean_local (J i) 1 (by omega : 4 ≤ n) x 0,← sub_div,abs_div,
      abs_neg,← Complex.sub_re]
    have hm : 1 ≤ |(m:ℝ)| := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast NeZero.pos m
    rw [mul_right_comm C]
    exact (div_le_self (abs_nonneg _) hm).trans ((Complex.abs_re_le_norm _).trans
      (ht.trans (mul_le_mul_of_nonneg_left (kj i) (by positivity))))
  have hd : Geometric {x : ι × ℝ | |x.2| ≤ 1} (fun n x => g x.1 n x.2) := by
    refine hf.derivative (fun x t => (x.1,x.2,t)) ?_
      (K:=6*K^2*K) (by positivity) 3 ?_
    · intro x hx t ht
      exact ⟨hx,by rw [abs_of_nonneg ht.1]; linarith [ht.2]⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    let _ : NeZero n := ⟨by omega⟩
    rintro ⟨i,x⟩ _ t ht
    simp only [f,hg i hn]
    refine (fieldMean_remainder (hh i) (hw i) (hy i) (J i) 1 hn m x
      (hs i hn x) (hz i hn x) ht).trans ?_
    gcongr
    · exact ky i
    · exact kj i
  refine hd.derivative (fun i t => (i,t)) ?_ (K:=6*K^2*(K*K)) (by positivity) 4 ?_
  · intro i _ t ht
    change |t| ≤ 1
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  intro i _ t ht
  simp only [hg i hn]
  have ht' := fieldDrift_remainder (hh i) (hw i) (J i) 1 hn (hc i hn) m (Y i) 0 ht
  rw [zero_add] at ht'
  refine ht'.trans ?_
  gcongr
  · exact kw i
  · exact ky i
  · exact kj i

end Kpz.Yangian.Periodic
