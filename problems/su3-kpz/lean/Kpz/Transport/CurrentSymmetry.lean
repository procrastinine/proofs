import Kpz.Transport.TwoCuts
import Kpz.Setting.Reflect

/-! Reflection and time reversal of the real two-bond current correlation. -/
noncomputable section
open Matrix Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma reflect_word (a : ℤ) {L : ℕ} (v : Fin L → Lt d) :
    rhoW (wd a v) = wd (1-a-L) (v ∘ Fin.rev) := by
  ext x : 1
  rw [rhoW_apply, wd_apply, wd_apply]
  unfold wfun
  by_cases h : a ≤ -x ∧ -x < a+L
  · rw [dif_pos h, dif_pos (by omega)]
    simp only [Function.comp_apply]
    congr 1; apply Fin.ext; simp only [Fin.val_rev]; omega
  · rw [dif_neg h, dif_neg (by omega)]

private lemma reflect_emb (a : ℤ) (L : ℕ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    Rf (emb a L Y) = emb (1-a-L) L (rv Y) := by
  let b : ℤ := 1-a-L
  have e : 1-b-L=a := by dsimp [b]; ring
  refine ext_coef fun w => ?_
  rw [Rf_apply]
  by_cases hw : SuppIn (Iv b L) w
  · obtain ⟨v,rfl⟩ := suppIn_iff_exists.mp hw
    rw [reflect_word,e,emb_apply_wd,emb_apply_wd,cf_rv]
  · change (emb a L Y : Word d → ℂ) (rhoW w) = (emb b L (rv Y) : Word d → ℂ) w
    rw [emb_apply_out _ _ hw, emb_apply_out _ _ (fun hh => hw (by
      obtain ⟨v,hv⟩ := suppIn_iff_exists.mp hh
      have he : w = wd b (v ∘ Fin.rev) := by rw [← reflect_word, ← hv, rhoW_rhoW]
      exact he ▸ wd_supp b _))]

lemma reflection_current (m : ℤ) : Rf (jv q m) = -jv q (-m-1) := by
  have he : (1-m-(2:ℕ):ℤ) = -m-1 := by ring
  rw [jv, reflect_emb, he, jv]
  have e : rv (jcur q (0:Fin 2) 1) = -jcur q 0 1 := by
    change Complex.I • rv ((loc (0:Fin 2) q-loc 1 q)*Psw 0 1) = _
    rw [rv_mul, rv_sub, rv_loc, rv_loc, rv_Psw, show Fin.rev (0:Fin 2) = 1 by decide,
      show Fin.rev (1:Fin 2) = 0 by decide, Psw_symm (show (1:Fin 2) ≠ 0 by decide),
      show loc (1:Fin 2) q - loc 0 q = -(loc 0 q-loc 1 q) by abel,
      neg_mul, smul_neg]
    rfl
  rw [e]
  change (embL (-m-1) 2) (-jcur q 0 1) = -((embL (-m-1) 2) (jcur q 0 1))
  exact map_neg _ _

def currentCorrelation (q : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (t : ℝ) :=
  (⟪jv q m,U t (jv q 0)⟫_ℂ).re

/-- The real-valued current observable agrees with the full complex Hilbert-space correlation. -/
theorem currentCorrelation_real (hqH : qᴴ = q) (m : ℤ) (t : ℝ) :
    (currentCorrelation q m t : ℂ) = ⟪jv q m,U t (jv q 0)⟫_ℂ := by
  have hJ (n : ℤ) : jv q n ∈ Hset := by
    apply emb_mem_Hset
    have hn : (0:Fin 2) ≠ 1 := by decide
    have sw : Psw 0 1*(loc (0:Fin 2) q-loc 1 q) = -((loc 0 q-loc 1 q)*Psw 0 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← loc_mul_Psw hn, ← loc'_mul_Psw hn]; abel
    rw [jcur,conjTranspose_smul,conjTranspose_mul,Psw_conjTranspose hn,conjTranspose_sub,
      conjTranspose_loc,conjTranspose_loc,hqH,sw,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  have h := inner_conj_of_Hset (hJ m) ((swapBond d).U_mem_Hset t (hJ 0))
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]; linarith

lemma translated_current (m n : ℤ) (t : ℝ) :
    (⟪jv q m, U t (jv q n)⟫_ℂ).re = currentCorrelation q (m-n) t := by
  unfold currentCorrelation
  have e : jv q m = Sh n (jv q (m-n)) := by rw [Sh_jv]; congr 1; ring
  calc _ = (⟪Sh n (jv q (m-n)), U t (Sh n (jv q 0))⟫_ℂ).re := by
          simp only [Sh_jv, zero_add, sub_add_cancel]
       _ = _ := by rw [(swapBond d).U_Sh, (Sh n).inner_map_map]

lemma currentCorrelation_space (m : ℤ) (t : ℝ) : currentCorrelation q (-m) t = currentCorrelation q m t := by
  have h := congrArg Complex.re ((Rf (d:=d)).inner_map_map (jv q m) (U t (jv q 0)))
  rw [Rf_U,reflection_current,reflection_current,map_neg,inner_neg_left,inner_neg_right,neg_neg,
    translated_current] at h
  rw [show -m-1-(-0-1) = -m by ring] at h
  exact h

lemma currentCorrelation_time (m : ℤ) (t : ℝ) : currentCorrelation q m (-t) = currentCorrelation q m t := by
  unfold currentCorrelation
  rw [← (swapBond d).inner_U_left, ← inner_conj_symm, Complex.conj_re, translated_current,
    zero_sub, currentCorrelation_space]
  rfl

lemma continuous_currentCorrelation (m : ℤ) : Continuous (currentCorrelation q m) :=
  Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) ((swapBond d).continuous_U _))

end Kpz.Transport
