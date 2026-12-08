import Kpz.Rows.Bridge
import Kpz.Transport.BondSpectralMeasure
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Filter Set Matrix Finset Real
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

def wallSign (x : ℤ) : ℝ := if x ≤ 0 then 1 else -1

def wallSite (q : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) (x : ℤ) :=
  (1 : Matrix (Fin d) (Fin d) ℂ) + ((μ * wallSign x : ℝ) : ℂ) • q

def wallDensity (q : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) (b : ℤ) (L : ℕ) :=
  tpv (fun j : Fin L => wallSite q μ (b+j))

def wallExpectation (q : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) (b : ℤ) (L : ℕ) (A : Hs d) : ℝ :=
  (⟪emb b L (wallDensity q μ b L),A⟫_ℂ).re

theorem wallSite_trace {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ) (x : ℤ) :
    trace (wallSite q μ x) = d := by simp [wallSite,hq]

theorem wallDensity_trace {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ) (b : ℤ) (L : ℕ) :
    trace (wallDensity q μ b L) = (d:ℂ)^L := by simp [wallDensity,trace_tpv,wallSite_trace hq]

theorem wallDensity_hermitian {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (μ : ℝ) (b : ℤ) (L : ℕ) :
    (wallDensity q μ b L)ᴴ = wallDensity q μ b L := by
  simp [wallDensity,tpv_conjTranspose,wallSite,conjTranspose_add,conjTranspose_smul,hH]

theorem wallExpectation_trace {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (μ : ℝ)
    (b : ℤ) (L : ℕ) (X : Matrix (Cfg d L) (Cfg d L) ℂ) :
    wallExpectation q μ b L (emb b L X) = (((d:ℂ)^L)⁻¹*trace (wallDensity q μ b L*X)).re := by
  rw [wallExpectation,inner_emb,wallDensity_hermitian hH]

def wallWord (q : Matrix (Fin d) (Fin d) ℂ) (w : Word d) : ℂ :=
  ∏ x ∈ w.support, (wallSign x : ℂ)*cL (w x) q

private theorem cL_wallSite {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ)
    (x : ℤ) (a : Lt d) :
    cL a (wallSite q μ x) = if a=0 then 1 else (μ : ℂ)*((wallSign x : ℂ)*cL a q) := by
  have h : cL a (wallSite q μ x)=cL a 1 + (μ*wallSign x:ℝ)*cL a q := by
    simp only [wallSite,cL,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
    ring
  rw [h,cL_one]
  by_cases ha : a=0
  · subst a; simp [cL, fL_zero,hq]
  · simp [ha]; ring

private def letters {L : ℕ} (v : Fin L → Lt d) := univ.filter (fun j => v j ≠ 0)

private theorem supported_letters (b : ℤ) {L : ℕ} (v : Fin L → Lt d) :
    (wd b v).support = (letters v).image (fun j : Fin L => b+(j:ℤ)) := by
  classical
  ext x
  constructor
  · intro hx
    have hI := wd_supp b v (Finset.mem_coe.mpr hx)
    change b ≤ x ∧ x < b+L at hI
    let j : Fin L := ⟨(x-b).toNat,by omega⟩
    have hfj : b + (j:ℤ) = x := by dsimp [j]; omega
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hfj⟩
    have h := Finsupp.mem_support_iff.mp hx
    rwa [←hfj,wd_apply_add] at h
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [Finsupp.mem_support_iff, wd_apply_add]
    exact (mem_filter.mp hj).2

private theorem product_letters {L : ℕ} (v : Fin L → Lt d) (μ : ℂ) (f : Fin L → ℂ) :
    (∏ j : Fin L, if v j=0 then 1 else μ*f j) = μ^(letters v).card*∏ j ∈ letters v, f j := by
  rw [←prod_const μ,←prod_mul_distrib,letters,prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : v j=0 <;> simp [h]

private theorem coefficient_wd {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ)
    (b : ℤ) {L : ℕ} (v : Fin L → Lt d) :
    cf v (wallDensity q μ b L) = (μ:ℂ)^(wd b v).support.card * wallWord q (wd b v) := by
  classical
  have hinj : Function.Injective (fun j : Fin L => b+(j:ℤ)) := fun i j h => Fin.ext (by dsimp at h; omega)
  simp only [wallDensity,cf_tpv,cL_wallSite hq,wallWord,supported_letters,Finset.card_image_of_injective _ hinj,
    prod_image hinj.injOn,wd_apply_add]
  exact product_letters v _ _

theorem wallDensity_coef {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ)
    (b : ℤ) (L : ℕ) {w : Word d} (hw : SuppIn (Iv b L) w) :
    (emb b L (wallDensity q μ b L) : Word d → ℂ) w = (μ:ℂ)^w.support.card * wallWord q w := by
  obtain ⟨v,rfl⟩ := suppIn_iff_exists.mp hw
  rw [emb_apply_wd,coefficient_wd hq]

def wallAmplitude (q : Matrix (Fin d) (Fin d) ℂ) (A : Hs d) (w : Word d) : ℝ :=
  (conj (wallWord q w) * A w).re

theorem wallExpectation_sum {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ)
    (b : ℤ) (L : ℕ) (A : Hs d) :
    wallExpectation q μ b L A = ∑ w ∈ wds b L, μ^w.support.card*wallAmplitude q A w := by
  classical
  rw [wallExpectation,inner_eq_sum _ _ (wds b L) (fun w hw => emb_apply_out b _ (fun h => hw (mem_wds.mpr h))),Complex.re_sum]
  apply sum_congr rfl
  intro w hw
  rw [wallDensity_coef hq μ b L (mem_wds.mp hw)]
  rw [map_mul, ←Complex.ofReal_pow, Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul]
  rfl

end Kpz.Experiment

