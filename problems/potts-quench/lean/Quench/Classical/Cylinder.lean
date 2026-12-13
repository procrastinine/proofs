module

public import Quench.Three.Spin.SampleLimit

/-!
# Passage from the square random-cluster torus to a cylinder

Both marked sites are even vertices in the diagonal coordinates of
the square grid. Exact removal of the ground transfer eigenvalue
from each summand works for every calibrated number of colours. The
three-state spectral separation then gives the cylinder limit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open SpinTorus Real Filter Topology

namespace RowSpectrum

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m : ℕ} [NeZero n] [NeZero m] {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}

def wave (S : RowSpectrum C n) (l : ℝ) (f : C → ℝ) (t s u : ℕ) :=
  ∑ i, ∑ b, (↑((S.line i).square (ringVacuum C n) l ^ u *
    (S.line b).square (ringVacuum C n) l ^ t * ‖S.spin f i b‖^2) : ℂ) *
    star (S.ratio i b ^ s)

theorem Orthonormal.wave_mul (ho : S.Orthonormal) (D : Calibrated C P) (f : C → ℝ)
    (t : Fin m) (s : Fin n) :
    S.wave l f t.val s.val (m-t.val) * (↑(growth C P n ^ m) : ℂ) =
      ↑(SpinTorus.correlation P f t s) := by
  rw [ho.correlation_expansion D,wave,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [strength,S.base_growth D,S.base_growth D,mul_pow,mul_pow]
  have he : growth C P n ^ m = growth C P n ^ (m-t.val) * growth C P n ^ t.val := by
    rw [← pow_add,Nat.sub_add_cancel t.isLt.le]
  rw [he]
  push_cast
  ring

theorem Orthonormal.torus_point (ho : S.Orthonormal) (D : Calibrated C P) {f : C → ℝ}
    (hf : ∑ c, f c = 0) (hv : FK.spinVariance f = 1) (t : Fin m) (s : Fin n) :
    S.wave l f t.val s.val (m-t.val) / (S.squareSize l m:ℂ) =
      ↑(prob C (even t s)) := by
  have hg : (↑(growth C P n ^ m) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (growth_pos D _) _).ne'
  have hs : (S.squareSize l m:ℂ) ≠ 0 := by
    exact_mod_cast (one_pos.trans_le (S.squareSize_ge D _)).ne'
  rw [div_eq_iff hs]
  apply mul_right_cancel₀ hg
  rw [ho.wave_mul D,SpinTorus.correlation,point_probability _ (bond_dual D)
    (bond_pos D.ang D.acute) hf,hv,mul_one,mul_assoc,← Complex.ofReal_mul,S.squareSize_mul D,
    Complex.ofReal_mul,mul_comm]

end RowSpectrum

namespace Three.Magnetic

open RowSpectrum Spectral Modular

variable {n : ℕ} [NeZero n] {S : RowSpectrum Colour n}

theorem IsolatedVacuum.line_limit (h : IsolatedVacuum S) (i : Fin n → Colour) :
    Tendsto (fun j : ℕ => (S.line i).square (ringVacuum Colour n) ell ^ j) atTop
      (𝓝 (if i ∈ Modular.window S origin then 1 else 0)) := by
  split
  next hi =>
    simp only [h.equal i hi,one_pow]
    exact tendsto_const_nhds
  next hi =>
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ((S.line i).square_nonneg _ _)
      ((h.drop i hi).trans_lt (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast NeZero.pos n))))

theorem IsolatedVacuum.size_limit (h : IsolatedVacuum S) :
    Tendsto (S.squareSize ell) atTop (𝓝 1) := by
  have ht := tendsto_finsetSum univ (fun i _ => h.line_limit i)
  simpa only [Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,h.single,
    Nat.cast_one] using! ht

theorem IsolatedVacuum.wave_limit (h : IsolatedVacuum S) (f : Colour → ℝ) (t s : ℕ) :
    Tendsto (S.wave ell f t s) atTop (𝓝 (vacuumWave S f t s)) := by
  let q (i b : Fin n → Colour) (x : ℝ) :=
    (↑(x * (S.line b).square (ringVacuum Colour n) ell ^ t * ‖S.spin f i b‖^2) : ℂ) *
      star (S.ratio i b ^ s)
  have he (i b) : Continuous (q i b) := by unfold q; fun_prop
  have ht := tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ
    (fun b _ => (he i b).continuousAt.tendsto.comp (h.line_limit i)))
  simpa only [Function.comp_apply,q,ite_mul,zero_mul,one_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Finset.sum_ite_irrel,sum_const_zero,Finset.sum_ite_mem,univ_inter] using! ht

def torusPoint (t : ℕ) (s : Fin n) (m : ℕ) :=
  prob Colour (even (⟨t,by omega⟩ : Fin (t+m+1)) s)

def cylinderPoint (t : ℕ) (s : Fin n) := limUnder atTop (torusPoint t s)

theorem IsolatedVacuum.cylinder_limit (h : IsolatedVacuum S) (ho : S.Orthonormal)
    {f : Colour → ℝ} (hf : ∑ c, f c = 0) (hv : FK.spinVariance f = 1)
    (t : ℕ) (s : Fin n) :
    Tendsto (fun m => (torusPoint t s m:ℂ)) atTop (𝓝 (vacuumWave S f t s.val)) := by
  have h₁ : Tendsto (fun m : ℕ => t+m+1) atTop atTop := by
    exact tendsto_atTop_mono (fun m => by simp only [id_eq];omega) tendsto_id
  have h₂ : Tendsto (fun m : ℕ => t+m+1-t) atTop atTop := by
    exact tendsto_atTop_mono (fun m => by simp only [id_eq];omega) tendsto_id
  have he := ((h.wave_limit f t s.val).comp h₂).div
    ((Complex.continuous_ofReal.tendsto _).comp (h.size_limit.comp h₁))
    (by simp)
  rw [Complex.ofReal_one,div_one] at he
  exact he.congr fun m => ho.torus_point calibrated hf hv
    (⟨t,by omega⟩ : Fin (t+m+1)) s

theorem IsolatedVacuum.cylinder_eq (h : IsolatedVacuum S) (ho : S.Orthonormal)
    {f : Colour → ℝ} (hf : ∑ c, f c = 0) (hv : FK.spinVariance f = 1)
    (t : ℕ) (s : Fin n) :
    (cylinderPoint t s : ℂ) = vacuumWave S f t s.val := by
  have ht := h.cylinder_limit ho hf hv t s
  have hr : Tendsto (torusPoint t s) atTop (𝓝 (vacuumWave S f t s.val).re) :=
    (Complex.continuous_re.tendsto _).comp ht
  exact tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp
    (show Tendsto (torusPoint t s) atTop (𝓝 (cylinderPoint t s)) from by
      rw [cylinderPoint,hr.limUnder_eq]
      exact hr)) ht

end Three.Magnetic

end Quench.Potts
