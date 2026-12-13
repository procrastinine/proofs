module

public import Kpz.Profile.WaveSchurRealMoments

/-!
# Distributing a discrete sum over its grid cells

Each term is divided by the width of the interval to the next node.
This gives a function on the whole real line with integral equal to
the sum, including the contribution from the first node.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur.Mesh

variable (M : Mesh)

def cell (n : ℕ) := Ico (M.s n) (M.s (n+1))

lemma cell_site {n : ℕ} {x : ℝ} (hx : x ∈ M.cell n) : M.site x = n := by
  have hb := M.brackets ((M.increases.monotone (Nat.zero_le n)).trans hx.1)
  rcases lt_trichotomy (M.site x) n with h|h|h
  · exact False.elim (hb.2.not_ge ((M.increases.monotone h).trans hx.1))
  · exact h
  · exact False.elim (hx.2.not_ge ((M.increases.monotone h).trans hb.1))

lemma cell_union : (⋃ n, M.cell n) = Ici (M.s 0) := by
  ext x
  rw [mem_iUnion,mem_Ici]
  constructor
  · rintro ⟨n,h⟩
    exact (M.increases.monotone (Nat.zero_le _)).trans h.1
  intro h
  exact ⟨M.site x,M.brackets h⟩

lemma cell_disjoint : Pairwise (Function.onFun Disjoint M.cell) := by
  intro n m h
  exact Set.disjoint_left.mpr fun _ hn hm =>
    h ((M.cell_site hn).symm.trans (M.cell_site hm))

def onGrid (a : ℕ → ℝ) (x : ℝ) :=
  if M.s 0 ≤ x then a (M.site x)/M.h else 0

lemma onGrid_cell (a : ℕ → ℝ) (n : ℕ) :
    EqOn (M.onGrid a) (fun _ => a n/M.h) (M.cell n) := by
  intro x hx
  rw [onGrid,ite_eq_left ((M.increases.monotone (Nat.zero_le _)).trans hx.1),M.cell_site hx]

lemma cell_integral (n : ℕ) (a : ℝ) :
    (∫ _x in M.cell n, a/M.h) = a := by
  rw [setIntegral_const,cell,volume_real_Ico,step,add_sub_cancel_left,
    max_eq_left M.pos.le,smul_eq_mul,mul_div_cancel₀ _ M.pos.ne']

theorem onGrid_integral {a : ℕ → ℝ} (ha : Summable a) :
    Integrable (M.onGrid a) ∧ (∫ x, M.onGrid a x) = ∑' n, a n := by
  have hi (n : ℕ) : IntegrableOn (M.onGrid a) (M.cell n) :=
    (integrableOn_const (by simp [cell])).congr_fun (M.onGrid_cell a n).symm measurableSet_Ico
  have hn (n : ℕ) : (∫ x in M.cell n, ‖M.onGrid a x‖) = ‖a n‖ := by
    refine (setIntegral_congr_fun measurableSet_Ico ?_).trans (M.cell_integral n ‖a n‖)
    intro x hx
    change ‖M.onGrid a x‖ = ‖a n‖/M.h
    rw [M.onGrid_cell a n hx,norm_div,norm_of_nonneg M.pos.le]
  have hs : Summable (fun n => ∫ x in M.cell n, ‖M.onGrid a x‖) := by
    simpa only [hn] using ha.norm
  have hu := integrableOn_iUnion_of_summable_integral_norm hi hs
  have hc := integral_iUnion (s:=M.cell) (fun _ => measurableSet_Ico) M.cell_disjoint hu
  rw [cell_union] at hu hc
  have h₀ : EqOn (M.onGrid a) (fun _ => 0) (Iio (M.s 0)) := by
    intro x hx
    exact ite_eq_right (not_le.mpr (mem_Iio.mp hx))
  have hf : Integrable (M.onGrid a) := by
    rw [← integrableOn_univ,← Iio_union_Ici (a:=M.s 0),integrableOn_union]
    exact ⟨integrableOn_zero.congr_fun h₀.symm measurableSet_Iio,hu⟩
  refine ⟨hf,?_⟩
  rw [← integral_add_compl (s:=Iio (M.s 0)) measurableSet_Iio hf,
    setIntegral_congr_fun measurableSet_Iio h₀,integral_zero,zero_add,compl_Iio,hc]
  exact tsum_congr fun n => (setIntegral_congr_fun measurableSet_Ico
    (M.onGrid_cell a n)).trans (M.cell_integral n _)

end Kpz.Profile.Schur.Mesh
