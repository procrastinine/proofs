module

public import Squeezing.WaveLocalizationConvolution

@[expose] public section

/-!
# Volterra estimates in the maximum row and column norms
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open DiffuseSpin (Schur)
variable {ι : Type*} [Fintype ι]
variable {G D H : ℝ → ι → ι → ℝ}
variable {B M K P T t : ℝ}

def regular (G : ℝ → ι → ι → ℝ) : Prop := ∀ i j, Continuous (fun t => G t i j)

def accumulate (G D : ℝ → ι → ι → ℝ) (t : ℝ) (i j : ι) :=
  ∫ u in (0:ℝ)..t, conv (G (t-u)) (D u) i j

theorem continuous_conv (hg : regular G) (hd : regular D) (t : ℝ) (i j : ι) :
    Continuous (fun u => conv (G (t-u)) (D u) i j) := by
  apply continuous_finsetSum
  intro k _
  exact ((hg i k).comp (continuous_const.sub continuous_id)).mul (hd k j)

theorem regular.fixed (hg : regular G) (F : ι → ι → ℝ) :
    regular (fun t => conv (G t) F) := by
  intro i j
  exact continuous_finsetSum _ (fun k _ => (hg i k).mul continuous_const)

theorem integrate_rows (f : ℝ → ι → ℝ) (ht : 0 ≤ t) (hc : ∀ i, Continuous (fun u => f u i))
    (h : ∀ u ∈ Set.Icc 0 t, ∑ i, f u i ≤ M) :
    ∑ i, (∫ u in (0:ℝ)..t, f u i) ≤ t*M := by
  rw [←intervalIntegral.integral_finsetSum (f:=fun i u => f u i)
    (fun i _ => (hc i).intervalIntegrable _ _)]
  have hi := (continuous_finsetSum univ (fun i _ => hc i)).intervalIntegrable
    (μ:=MeasureTheory.volume) 0 t
  apply (intervalIntegral.integral_mono_on ht hi (continuous_const.intervalIntegrable _ _) h).trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem schur_accumulate (hg : regular G) (hd : regular D) (ht : t ∈ Set.Icc 0 T)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (hG : ∀ u ∈ Set.Icc 0 T, Schur (G u) P)
    (hD : ∀ u ∈ Set.Icc 0 T, Schur (D u) M) :
    Schur (accumulate G D t) (T*(P*M)) := by
  have hh (u) (hu : u ∈ Set.Icc 0 t) : Schur (conv (G (t-u)) (D u)) (P*M) := by
    exact schur_conv (hG _ ⟨sub_nonneg.mpr hu.2,
      (sub_le_self _ hu.1).trans ht.2⟩) (hD u ⟨hu.1,hu.2.trans ht.2⟩)
  have he := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hp hm)
  refine ⟨mul_nonneg (ht.1.trans ht.2) (mul_nonneg hp hm),?_,?_,?_⟩
  · intro i j
    exact intervalIntegral.integral_nonneg ht.1 (fun u hu => (hh u hu).nonneg i j)
  · intro i
    exact (integrate_rows (fun u => conv (G (t-u)) (D u) i) ht.1
      (continuous_conv hg hd t i) (fun u hu => (hh u hu).row i)).trans he
  intro j
  exact (integrate_rows (fun u i => conv (G (t-u)) (D u) i j) ht.1
    (fun i => continuous_conv hg hd t i j) (fun u hu => (hh u hu).column j)).trans he

omit [Fintype ι] in
theorem absorb {β : Type*} (f : β → ℝ) (hn : ∀ i, 0 ≤ f i) (hf : BddAbove (Set.range f))
    (hs : ∀ b, 0 ≤ b → (∀ i, f i ≤ b) → ∀ i, f i ≤ M+b/2) :
    ∀ i, f i ≤ 2*M := by
  intro i
  let b := sSup (Set.range f)
  have hh (j) : f j ≤ b := le_csSup hf (Set.mem_range_self _)
  have he : b ≤ M+b/2 := by
    apply csSup_le ⟨_,Set.mem_range_self i⟩
    rintro y ⟨j,rfl⟩
    exact hs b ((hn i).trans (hh i)) hh j
  linarith only [he,hh i]

omit [Fintype ι] in
theorem finite_bound {α : Type*} [Finite α] (f : ℝ → α → ℝ)
    (h : ∀ i, Continuous (fun u => f u i)) (T : ℝ) :
    BddAbove (Set.range (fun p : Set.Icc (0:ℝ) T × α => f p.1 p.2)) := by
  have hb (i) : ∃ b, ∀ u ∈ Set.Icc 0 T, f u i ≤ b := by
    obtain ⟨b,hb⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) T)).bddAbove_image
      (h i).continuousOn
    exact ⟨b,fun u hu => hb ⟨u,hu,rfl⟩⟩
  choose b hb using hb
  obtain ⟨m,hm⟩ := (Set.finite_range b).bddAbove
  refine ⟨m,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (hb p.2 _ p.1.property).trans (hm (Set.mem_range_self _))

end Squeezing.WaveLocalization
