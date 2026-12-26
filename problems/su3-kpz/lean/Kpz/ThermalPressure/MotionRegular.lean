import Kpz.ThermalPressure.RegularMass
import Kpz.ThermalPressure.PairMean
import Kpz.ThermalPressure.PairLists
import Kpz.ThermalPressure.VarianceFourier
import Kpz.ThermalPressure.CellVariance
import Kpz.ThermalPressure.KernelExterior

/-!
# The variance of the integrated current as a function of the momentum

At a time `t ≤ N³` the variance of the integrated current changes by at most
`N⁴/y + N⁶ y^Q |k-k'|` between two momenta, where `y` is any scale between a power of the
logarithm of `N` and a small power of `N`. The momentum is therefore resolved on a scale just
below `1/N²`. The same estimate is proved for the pair form at two times, which also contains the
asymmetry of the current spectrum (`motion_pair`). The form is compared with the mass of a vector that
is a combination of the vectors of a few lists of rows. This mass is regular in the momentum because
the lists are almost local, and the lists are chosen such that the comparison is good at both momenta.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace Kpz.ThermalPressure.Joint
open ThermalTransport

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The hat depends only on the function that represents the translation. -/
lemma Model.bump_congr {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {E' : Equilibrium H'} {ι' : Type*} {R' : ι' → H' →L[ℂ] H'}
    {ρ' : C(X,ℂ) →⋆ₐ[ℂ] (H' →L[ℂ] H')} {A : Model E R ρ} {A' : Model E' R' ρ'}
    (hs : A'.space = A.space) (k h : ℝ) : A'.bump k h = A.bump k h := by
  funext x
  apply Subtype.ext
  change max 0 (1 - ‖((Complex.arg (A'.space 1 x):ℝ) : AddCircle (2*Real.pi)) - k‖/h) =
    max 0 (1 - ‖((Complex.arg (A.space 1 x):ℝ) : AddCircle (2*Real.pi)) - k‖/h)
  rw [hs]

/-- The arithmetic of the comparison at a momentum that is large compared with the hat, with all
quantities divided by the width of the hat and the square of the momentum. -/
private lemma centre_normal {χ V w z p s e q Z : ℝ} (hχ : 0 < χ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hs : 2/5 ≤ s) (hs₁ : s ≤ 1) (hV : 0 ≤ V) (hVZ : V ≤ Z) (heZ : e ≤ Z)
    (hp : 0 ≤ p) (a₁ : |2*Real.pi*w - χ*(s*V/2)| ≤ 6*χ*q*Z) (a₂ : |w-z| ≤ e)
    (a₃ : |z - s*p| ≤ 3*q*p) (a₄ : s*p ≤ 4*z) :
    |χ/(4*Real.pi)*V - p| ≤ 5/2*e + q*Z*(85*χ+75) := by
  have hπ := Real.pi_gt_three
  have hZ : 0 ≤ Z := hV.trans hVZ
  have hs₀ : 0 < s := by linarith
  obtain ⟨T,hT⟩ : ∃ T, T = s*(χ/(4*Real.pi)*V) := ⟨_,rfl⟩
  have hT₁ : 2*Real.pi*T = χ*(s*V/2) := by rw [hT]; field_simp; ring
  have h₁ : |w - T| ≤ χ*q*Z := by
    rw [← hT₁,← mul_sub,abs_mul,abs_of_pos (by positivity)] at a₁
    have h₂ : 6*|w-T| ≤ 2*Real.pi*|w-T| := by gcongr; linarith
    linarith
  have hTZ : T ≤ χ*Z/12 := by
    have h₂ : 12*T ≤ 2*Real.pi*T*2 := by
      have : 0 ≤ T := by rw [hT]; positivity
      nlinarith
    have h₃ : χ*(s*V/2) ≤ χ*(1*Z/2) := by gcongr
    rw [hT₁] at h₂
    linarith
  have hχZ : 0 ≤ χ*Z := by positivity
  have hqχ : χ*q*Z ≤ χ*Z := by
    calc _ = q*(χ*Z) := by ring
      _ ≤ _ := mul_le_of_le_one_left hχZ hq₁
  have h₂ := abs_le.mp h₁
  have h₃ := abs_le.mp a₂
  have hpZ : p ≤ 11*(χ*Z)+10*Z := by
    have h₄ : 2/5*p ≤ s*p := by gcongr
    linarith [h₂.2,h₃.1]
  have hqp : q*p ≤ q*(11*(χ*Z)+10*Z) := by gcongr
  have h₄ : |T - s*p| ≤ χ*q*Z + e + 3*(q*p) := by
    have h₅ := abs_le.mp a₃
    rw [abs_le]
    constructor <;> linarith [h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2]
  have h₅ : T - s*p = s*(χ/(4*Real.pi)*V - p) := by rw [hT]; ring
  rw [h₅,abs_mul,abs_of_pos hs₀] at h₄
  have h₆ : 2/5*|χ/(4*Real.pi)*V - p| ≤ s*|χ/(4*Real.pi)*V - p| := by gcongr
  linarith [show q*Z*(85*χ+75) = 5/2*(χ*q*Z) + 15/2*(q*(11*(χ*Z)+10*Z)) by ring]

/-- The comparison at a momentum that is large compared with the width of the hat. -/
lemma centre_arith {χ D V P W Q E₁ e₁ h r k Z L V₁ : ℝ} (hχ : 0 < χ) (hh : 0 < h) (hr : 0 < r)
    (hrk : r ≤ |k|) (hkπ : |k| ≤ Real.pi) (hhr : h ≤ r) (hP : 0 ≤ P) (hD₁ : 2/5*k^2 ≤ D^2)
    (hD₂ : D^2 ≤ k^2) (hV : 0 ≤ V) (hVV : V ≤ V₁) (hV₁ : V₁ ≤ Z) (hL : L ≤ Z)
    (he₀ : 0 ≤ e₁) (heZ : e₁ ≤ Z) (hE : E₁ = h*k^2*e₁)
    (a₁ : |2*Real.pi*W - h*(χ*(D^2/2*V))| ≤ h*(χ*(h*(2*|k| *V₁ + k^2*L))))
    (a₂ : |W - Q| ≤ E₁) (a₃ : |Q - D^2*P| ≤ 3*h*|k| *P) (a₄ : D^2*P ≤ 4*Q) :
    |χ/(4*Real.pi)*V - P/h| ≤ 5/2*e₁ + h/r*Z*(85*χ+75) := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have hk₀ : 0 < |k| := hr.trans_le hrk
  have hkk : k^2 = |k|^2 := (sq_abs k).symm
  have hk₂ : 0 < k^2 := by rw [hkk]; positivity
  have hZ₀ : 0 ≤ Z := he₀.trans heZ
  have hhk : 0 < h*k^2 := by positivity
  obtain ⟨q,hq⟩ : ∃ q, q = h/r := ⟨_,rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hq₁ : q ≤ 1 := by rw [hq]; exact (div_le_one hr).mpr hhr
  have hhq : h ≤ q*|k| := by
    rw [hq,div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hrk hh.le
  have hk' : k ≠ 0 := by rintro rfl; simp at hk₀
  rw [← hq]
  refine centre_normal (w := W/(h*k^2)) (z := Q/(h*k^2)) (p := P/h) (s := D^2/k^2) hχ hq₀.le hq₁
    ((le_div_iff₀ hk₂).mpr hD₁) ((div_le_one hk₂).mpr hD₂) hV (hVV.trans hV₁) heZ
    (by positivity) ?_ ?_ ?_ ?_
  · have h₁ : 2*Real.pi*(W/(h*k^2)) - χ*(D^2/k^2*V/2) =
        (2*Real.pi*W - h*(χ*(D^2/2*V)))/(h*k^2) := by field_simp
    rw [h₁,abs_div,abs_of_pos hhk,div_le_iff₀ hhk]
    refine a₁.trans ?_
    have h₂ : h*(2*|k| *V₁ + k^2*L) ≤ 6*q*Z*k^2 := by
      have b₁ : h*(2*|k| *V₁) ≤ 2*q*Z*k^2 := by
        calc _ ≤ (q*|k|)*(2*|k| *Z) :=
              mul_le_mul hhq (by gcongr) (mul_nonneg (by positivity) (hV.trans hVV)) (by positivity)
          _ = _ := by rw [hkk]; ring
      have b₂ : h*(k^2*L) ≤ 4*q*Z*k^2 := by
        calc _ ≤ (q*4)*(k^2*Z) := by
              have : h ≤ q*4 := hhq.trans (by gcongr; linarith)
              exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hk₂.le) hh.le).trans
                (mul_le_mul_of_nonneg_right this (by positivity))
          _ = _ := by ring
      linarith
    calc h*(χ*(h*(2*|k| *V₁ + k^2*L))) ≤ h*(χ*(6*q*Z*k^2)) := by gcongr
      _ = _ := by ring
  · rw [← sub_div,abs_div,abs_of_pos hhk,div_le_iff₀ hhk]
    rw [hE] at a₂
    linarith
  · have h₁ : Q/(h*k^2) - D^2/k^2*(P/h) = (Q - D^2*P)/(h*k^2) := by field_simp
    rw [h₁,abs_div,abs_of_pos hhk,div_le_iff₀ hhk]
    refine a₃.trans ?_
    have h₂ : h*|k| ≤ q*k^2 := by
      calc _ ≤ q*|k| *|k| := by gcongr
        _ = _ := by rw [hkk]; ring
    calc 3*h*|k| *P = 3*(h*|k|)*P := by ring
      _ ≤ 3*(q*k^2)*P := by gcongr
      _ = _ := by field_simp
  · have h₁ : D^2/k^2*(P/h) = (D^2*P)/(h*k^2) := by field_simp
    have h₂ : 4*(Q/(h*k^2)) = (4*Q)/(h*k^2) := by ring
    rw [h₁,h₂]
    gcongr

end Kpz.ThermalPressure.Joint

namespace Kpz.ThermalPressure.Kernel
open Joint Joint.RowFamily
open Kpz.ThermalRegister.Casimir (angle angle_pos angle_le_one)

/-- The width `N/y²`, the largest rapidity `N y⁶` and the smallest angle `1/(20 y¹⁶)` satisfy the
conditions of the register estimate. -/
lemma scale_admissible (T w : ℝ) : ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∀ N y : ℝ, y₀ ≤ y → y^400 ≤ N →
    8 ≤ N/y^2 ∧ w ≤ N/y^2 ∧ N/y^2 ≤ N ∧ N/y^2 ≤ N*y^6 ∧ 1/N ≤ 1/(20*y^16) ∧
    1/(20*y^16) ≤ 1 ∧ ∀ s u : ℝ, N/y^2-1 ≤ s → s ≤ 2*(N/y^2)+1 → |u| ≤ N*y^6 →
      s ≤ 3*N ∧ 1/(20*y^16) ≤ angle s u ∧ T ≤ s*angle s u^18 := by
  refine ⟨2+|T| *(2*20^18)+|w|,by linarith [abs_nonneg w,show 0 ≤ |T| *(2*20^18) by positivity],
    fun N y hy hN => ?_⟩
  have hT₀ : 0 ≤ |T| *(2*20^18) := by positivity
  have hy₂ : 2 ≤ y := by linarith [abs_nonneg w]
  have hy₁ : 1 ≤ y := by linarith
  have hy₀ : 0 < y := by linarith
  have hyT : |T| *(2*20^18) ≤ y := by linarith [abs_nonneg w]
  have hyw : w ≤ y := by linarith [le_abs_self w]
  have hN₀ : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hM : y^398 ≤ N/y^2 := by
    rw [le_div_iff₀ (by positivity),← pow_add]; exact hN
  have hy₃ : y ≤ y^398 := le_self_pow₀ hy₁ (by norm_num)
  have h₈ : 8 ≤ N/y^2 := by
    have h₁ : (2:ℝ)^3 ≤ y^3 := pow_le_pow_left₀ (by norm_num) hy₂ 3
    have h₂ : y^3 ≤ y^398 := pow_le_pow_right₀ hy₁ (by norm_num)
    linarith
  have hMN : N/y^2 ≤ N := div_le_self hN₀.le (one_le_pow₀ hy₁)
  have hNU : N ≤ N*y^6 := le_mul_of_one_le_right hN₀.le (one_le_pow₀ hy₁)
  have hy₁₆ : (1:ℝ) ≤ y^16 := one_le_pow₀ hy₁
  have hγ₁ : 1/(20*y^16) ≤ 1/20 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  refine ⟨h₈,hyw.trans (hy₃.trans hM),hMN,hMN.trans hNU,?_,by linarith,fun s u hs hs' hu => ?_⟩
  · refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ hN)
    have h₁ : (20:ℝ) ≤ y^384 := by
      have h₂ : (2:ℝ)^5 ≤ y^5 := pow_le_pow_left₀ (by norm_num) hy₂ 5
      have h₃ : y^5 ≤ y^384 := pow_le_pow_right₀ hy₁ (by norm_num)
      linarith
    calc 20*y^16 ≤ y^384*y^16 := by gcongr
      _ = _ := by rw [← pow_add]
  obtain ⟨M,hMd⟩ : ∃ M, M = N/y^2 := ⟨_,rfl⟩
  rw [← hMd] at h₈ hs hs' hM hMN
  have hsM : M/2 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  obtain ⟨γ,hγ⟩ : ∃ γ, γ = 1/(20*y^16) := ⟨_,rfl⟩
  rw [← hγ] at hγ₁ ⊢
  have hγ₀ : 0 < γ := by rw [hγ]; positivity
  have hang : γ ≤ angle s u := by
    unfold Kpz.ThermalRegister.Casimir.angle
    rw [le_div_iff₀ (by positivity)]
    have h₁ : u^2 ≤ (N*y^6)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h₂ : (M/2)^2 ≤ s^2 := pow_le_pow_left₀ (by linarith) hsM 2
    have h₃ : γ*(4*(N*y^6)^2) = M^2/5 := by rw [hγ,hMd]; field_simp; ring
    have h₄ : γ*(4*u^2) ≤ γ*(4*(N*y^6)^2) := by gcongr
    have h₅ : γ*s^2 ≤ 1/20*s^2 := by gcongr
    have h₆ : 0 ≤ M^2 := sq_nonneg _
    linarith [show (M/2)^2 = M^2/4 by ring]
  refine ⟨by linarith,hang,?_⟩
  have h₁ : M/2*γ^18 ≤ s*angle s u^18 := by gcongr
  refine le_trans ?_ h₁
  have h₂ : y ≤ N/y^290 := by
    rw [le_div_iff₀ (by positivity)]
    calc y*y^290 = y^291 := by ring
      _ ≤ y^400 := pow_le_pow_right₀ hy₁ (by norm_num)
      _ ≤ N := hN
  have h₃ : M/2*γ^18 = N/y^290/(2*20^18) := by rw [hγ,hMd]; field_simp
  rw [h₃,le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self T) (by norm_num)).trans (hyT.trans h₂)

/-- The size of the error of the comparison on the hat. -/
private lemma resolution_arith {K₁ J N y t h k σ Λ : ℝ} (hK : 0 ≤ K₁) (hJ : 0 ≤ J) (hy : 1 ≤ y)
    (hyN : y^2 ≤ N) (ht : 0 ≤ t) (htN : t ≤ N^3) (hh : 0 ≤ h) (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 2*|k|)
    (hΛ₀ : 0 ≤ Λ) (hΛ : Λ ≤ y) (hk : 1/N^16 ≤ |k|) :
    K₁*(2*h)*(σ^2*Λ*(t*(1+(J+1)*(N/y^2)) + t^2/(N*y^6*(N/y^2))) + t*(1/N^40)) ≤
      h*k^2*(K₁*(8*(J+3)+2)*(N^4/y)) := by
  have hy₀ : 0 < y := by linarith
  have hN₁ : 1 ≤ N := (one_le_pow₀ hy).trans hyN
  have hN₀ : 0 < N := by linarith
  have hyN' : y ≤ N := (le_self_pow₀ hy two_ne_zero).trans hyN
  have hM : 1 ≤ N/y^2 := (one_le_div (by positivity)).mpr hyN
  have p₁ : t*(1+(J+1)*(N/y^2)) ≤ (J+2)*(N^4/y^2) := by
    calc _ ≤ N^3*((J+2)*(N/y^2)) := by gcongr; linarith
      _ = _ := by ring
  have p₂ : t^2/(N*y^6*(N/y^2)) ≤ N^4/y^2 := by
    have h₁ : N*y^6*(N/y^2) = N^2*y^4 := by field_simp
    rw [h₁]
    calc _ ≤ (N^3)^2/(N^2*y^2) := by
          gcongr ?_/(_*?_)
          · exact pow_le_pow_left₀ ht htN 2
          · exact pow_le_pow_right₀ hy (by norm_num)
      _ = _ := by field_simp
  have hσ₂ : σ^2 ≤ 4*k^2 := by
    have := pow_le_pow_left₀ hσ₀ hσ 2
    rwa [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at this
  have p₃ : σ^2*Λ*(t*(1+(J+1)*(N/y^2)) + t^2/(N*y^6*(N/y^2))) ≤ 4*(J+3)*(k^2*(N^4/y)) := by
    calc _ ≤ 4*k^2*y*((J+2)*(N^4/y^2) + N^4/y^2) := by gcongr
      _ = _ := by field_simp; ring
  have p₄ : t*(1/N^40) ≤ k^2*(N^4/y) := by
    have h₁ : (1/N^16)^2 ≤ k^2 := by rw [← sq_abs k]; exact pow_le_pow_left₀ (by positivity) hk 2
    calc _ ≤ N^3*(1/N^40) := by gcongr
      _ = 1/N^37 := by field_simp
      _ ≤ 1/N^29 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))
      _ = (1/N^16)^2*(N^4/N) := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ K₁*(2*h)*(4*(J+3)*(k^2*(N^4/y)) + k^2*(N^4/y)) := by gcongr
    _ = _ := by ring

/-- The widths of the hat and of the excluded interval around zero. -/
private lemma scale_widths {N h r : ℝ} (hN : 2 ≤ N) (hh : h = 1/N^64) (hr : r = 1/N^16) :
    0 < h ∧ 0 < r ∧ h ≤ r/8 ∧ r ≤ 1/4 := by
  have hN₁ : 1 ≤ N := by linarith
  have hN₀ : 0 < N := by linarith
  refine ⟨by rw [hh]; positivity,by rw [hr]; positivity,?_,?_⟩
  · rw [hh,hr,div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h₁ : (2:ℝ)^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hN 3
    have h₂ : N^3 ≤ N^48 := pow_le_pow_right₀ hN₁ (by norm_num)
    calc N^16*8 ≤ N^16*N^48 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [← pow_add]
  · rw [hr]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h₁ : (2:ℝ)^2 ≤ N^2 := pow_le_pow_left₀ (by norm_num) hN 2
    have h₂ : N^2 ≤ N^16 := pow_le_pow_right₀ hN₁ (by norm_num)
    linarith

private lemma intensity_arith {N y c D : ℝ} {d : ℕ} (hN : N ≠ 0) (hy : y ≠ 0) :
    N^3*((3*d*c)*D/(N/y^2)^(2+1)) = 3*d*c*D*y^6 := by
  change N^3*((3*d*c)*D/(N/y^2)^3) = _
  field_simp

/-- The comparison at a centre, for the widths `h = N⁻⁶⁴` and `r = N⁻¹⁶`. -/
private lemma centre_scale {χ V₀ K₃ K₄ K₅ C L N y t k h W Q M D V E₁ : ℝ} (hχ : 0 < χ)
    (hV₀ : 0 ≤ V₀) (hK₃ : 0 ≤ K₃) (hC : 0 ≤ C) (hN : 1 ≤ N) (hyp : 0 < y) (hy : 1 ≤ y)
    (hyN : y ≤ N) (hk : |k| ≤ Real.pi) (hrk : 1/N^16 ≤ |k|) (hh : h = 1/N^64)
    (hK₄ : K₄ = V₀+32*C/χ+K₃) (hK₅ : K₅ = 5/2*K₃+K₄*(85*χ+75)) (ht : 0 ≤ t) (htN : t ≤ N^3)
    (hLN : L ≤ 32*C/χ*N^12) (hM : 0 ≤ M) (hD₁ : 7/11*|k| ≤ D) (hD : D^2 ≤ k^2)
    (hV : 0 ≤ V) (hVV : V ≤ t^2*V₀) (hE₁ : E₁ = h*k^2*(K₃*(N^4/y)))
    (a₁ : |2*Real.pi*W - h*(χ*(D^2/2*V))| ≤ h*(χ*(h*(2*|k| *(t^2*V₀) + k^2*L))))
    (a₂ : |W - Q| ≤ E₁) (a₃ : |Q - D^2*M| ≤ 3*h*|k| *M) (a₄ : D^2*M ≤ 4*Q) :
    |χ/(4*Real.pi)*V - M/h| ≤ K₅*(N^4/y) := by
  have hN₀ : 0 < N := by linarith
  have hCχ : 0 ≤ 32*C/χ := by positivity
  have hK₄₀ : 0 ≤ K₄ := by rw [hK₄]; positivity
  have hNy : 1 ≤ N^4/y := by
    rw [one_le_div hyp]; exact hyN.trans (le_self_pow₀ hN (by norm_num))
  have hZZ (x : ℝ) (hx : x ≤ V₀+32*C/χ+K₃) : x*N^12 ≤ K₄*N^12 := by rw [hK₄]; gcongr
  have b₁ : 2/5*k^2 ≤ D^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) hD₁ 2
    rw [mul_pow,sq_abs] at h₁
    linarith [sq_nonneg k]
  have b₂ : t^2*V₀ ≤ K₄*N^12 := by
    refine le_trans ?_ (hZZ V₀ (by linarith))
    calc _ ≤ (N^3)^2*V₀ := by gcongr
      _ = V₀*N^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) hV₀
  have b₃ : K₃*(N^4/y) ≤ K₄*N^12 := by
    refine le_trans ?_ (hZZ K₃ (by linarith))
    exact mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hy).trans
      (pow_le_pow_right₀ hN (by norm_num))) hK₃
  have b₄ : h ≤ 1/N^16 := by
    rw [hh]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  refine (centre_arith (V₁ := t^2*V₀) (Z := K₄*N^12) (r := 1/N^16) hχ (by rw [hh]; positivity)
    (by positivity) hrk hk b₄ hM b₁ hD hV hVV b₂ (hLN.trans (hZZ _ (by linarith)))
    (by positivity) b₃ hE₁ a₁ a₂ a₃ a₄).trans ?_
  have h₁ : h/(1/N^16)*N^12 ≤ 1 := by
    have h₂ : h/(1/N^16)*N^12 = 1/N^36 := by rw [hh]; field_simp
    rw [h₂,div_le_one (by positivity)]
    exact one_le_pow₀ hN
  have h₃ : h/(1/N^16)*(K₄*N^12)*(85*χ+75) ≤ K₄*(85*χ+75)*(N^4/y) := by
    calc _ = K₄*(85*χ+75)*(h/(1/N^16)*N^12) := by ring
      _ ≤ K₄*(85*χ+75)*(N^4/y) := by gcongr; exact h₁.trans hNy
  rw [hK₅,add_mul]
  linarith

/-- The difference of two averaged masses for the width `h = N⁻⁶⁴`. -/
private lemma mass_scale {K₂ K₆ c₁ N y h x a b δ : ℝ} {P : ℕ} (hK₂ : 0 ≤ K₂) (hx₀ : 0 ≤ x)
    (hy : 1 ≤ y) (hN : 1 ≤ N) (hlog : (1+Real.log N)^14 ≤ y) (hyN : y^60 ≤ N)
    (h₂ : (1+x)^10 ≤ c₁*y^60) (hh : h = 1/N^64) (hK₆ : K₆ = K₂*c₁*400^P) (hyN₁ : y ≤ N)
    (H : |a-b| ≤ K₂*(1+x)^10*(h*|δ| *((N^2*(1/(1/(20*y^16)))^P*Real.log N^2)^2*N^2) + N/N^66)) :
    |a/h - b/h| ≤ K₆*(N^6*y^(32*P+61)*|δ| + N^4/y) := by
  have hN₀ : 0 < N := by linarith
  have hyp : 0 < y := by linarith
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have h400 : (1:ℝ) ≤ 400^P := one_le_pow₀ (by norm_num)
  have hNy : 1 ≤ N^4/y := by
    rw [one_le_div hyp]; exact hyN₁.trans (le_self_pow₀ hN (by norm_num))
  rw [← sub_div,abs_div,abs_of_pos hh₀,div_le_iff₀ hh₀]
  refine H.trans ?_
  have hlog₄ : Real.log N^4 ≤ y := by
    refine le_trans ?_ hlog
    calc _ ≤ (1+Real.log N)^4 := pow_le_pow_left₀ hlogN (by linarith) 4
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : (N^2*(1/(1/(20*y^16)))^P*Real.log N^2)^2*N^2 ≤ 400^P*(N^6*y^(32*P+1)) := by
    rw [one_div_one_div]
    have h₄ : ((20*y^16)^P)^2 = 400^P*y^(32*P) := by
      calc _ = ((20*y^16)^2)^P := by rw [← pow_mul,← pow_mul,mul_comm P 2]
        _ = (400*y^32)^P := by congr 1; ring
        _ = _ := by rw [mul_pow,← pow_mul]
    calc _ = N^6*((20*y^16)^P)^2*Real.log N^4 := by ring
      _ ≤ N^6*((20*y^16)^P)^2*y := by gcongr
      _ = _ := by rw [h₄]; ring
  have h₅ : N/N^66 = h*(1/N) := by rw [hh]; field_simp
  have h₆ : y^60/N ≤ 400^P*(N^4/y) :=
    ((div_le_one hN₀).mpr hyN).trans (one_le_mul_of_one_le_of_one_le h400 hNy)
  have hc₁ : 0 ≤ c₁ := by
    have : 0 ≤ c₁*y^60 := (by positivity : (0:ℝ) ≤ (1+x)^10).trans h₂
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [h₅]
  calc _ ≤ K₂*(c₁*y^60)*(h*|δ| *(400^P*(N^6*y^(32*P+1))) + h*(1/N)) := by gcongr
    _ = K₂*c₁*(400^P*(N^6*y^(32*P+61)*|δ|) + y^60/N)*h := by ring
    _ ≤ K₂*c₁*(400^P*(N^6*y^(32*P+61)*|δ|) + 400^P*(N^4/y))*h := by gcongr
    _ = _ := by rw [hK₆]; ring

/-- The passage from two centres to two arbitrary momenta. -/
private lemma regular_scale {V : ℝ → ℝ} {χ C K₅ K₆ N y r L Z k k' : ℝ} (hχ : 0 < χ)
    (hC : 0 ≤ C) (hK₆ : 0 ≤ K₆) (hy : 1 ≤ y) (hN : 1 ≤ N)
    (hZ₀ : 0 ≤ Z) (hZN : Z ≤ N) (hyN : y ≤ N) (hrd : r = 1/N^16) (hr₀ : 0 < r) (hr₁ : r ≤ 1/4)
    (hL₀ : 0 ≤ L) (hLN : L ≤ 32*C/χ*N^12) (hlip : ∀ k l, |V k - V l| ≤ |k-l| *L)
    (hcentre : ∀ k₁ k₂, 2*r ≤ |k₁| → |k₁| ≤ Real.pi → 2*r ≤ |k₂| → |k₂| ≤ Real.pi → ∃ m₁ m₂ : ℝ,
      |χ/(4*Real.pi)*V k₁ - m₁| ≤ K₅*(N^4/y) ∧ |χ/(4*Real.pi)*V k₂ - m₂| ≤ K₅*(N^4/y) ∧
        |m₁ - m₂| ≤ K₆*(N^6*Z*|k₁-k₂| + N^4/y))
    (hk : |k| ≤ Real.pi) (hk' : |k'| ≤ Real.pi) :
    |V k - V k'| ≤ (4*(32*C/χ)+4*Real.pi/χ*(2*K₅+6*K₆))*(N^4/y + N^6*Z*|k-k'|) := by
  have hN₀ : 0 < N := by linarith
  have hyp : 0 < y := by linarith
  have hNy : 1 ≤ N^4/y := by
    rw [one_le_div hyp]; exact hyN.trans (le_self_pow₀ hN (by norm_num))
  obtain ⟨k₁,hk₁,hk₂,hk₃⟩ := near_centre hk hr₀ hr₁
  obtain ⟨k₂,hl₁,hl₂,hl₃⟩ := near_centre hk' hr₀ hr₁
  obtain ⟨m₁,m₂,e₁,e₂,e₃⟩ := hcentre k₁ k₂ hk₂ (by linarith) hl₂ (by linarith)
  have hK₅ : 0 ≤ K₅*(N^4/y) := (abs_nonneg _).trans e₁
  have hrL : 2*r*L ≤ 2*(32*C/χ)*(N^4/y) := by
    calc _ ≤ 2*(1/N^16)*(32*C/χ*N^12) :=
          mul_le_mul (by rw [hrd]) hLN hL₀ (by positivity)
      _ = 2*(32*C/χ)*(1/N^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (((div_le_one (by positivity)).mpr (one_le_pow₀ hN)).trans hNy) (by positivity)
  have e₄ : |V k - V k₁| ≤ 2*(32*C/χ)*(N^4/y) := by
    refine ((hlip k k₁).trans (mul_le_mul_of_nonneg_right ?_ hL₀)).trans hrL
    rw [abs_sub_comm]; exact hk₁
  have e₅ : |V k₂ - V k'| ≤ 2*(32*C/χ)*(N^4/y) :=
    ((hlip k₂ k').trans (mul_le_mul_of_nonneg_right hl₁ hL₀)).trans hrL
  have hkk : |k₁-k₂| ≤ |k-k'| + 4*r := by
    calc |k₁-k₂| = |(k₁-k)+(k-k')+(-(k₂-k'))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_neg _).le)
      _ ≤ _ := by linarith
  have e₆ : N^6*Z*|k₁-k₂| ≤ N^6*Z*|k-k'| + 4*(N^4/y) := by
    calc _ ≤ N^6*Z*(|k-k'| + 4*r) := by gcongr
      _ = N^6*Z*|k-k'| + 4*(N^6*Z*r) := by ring
      _ ≤ _ := by
        have h₁ : N^6*Z*r ≤ N^4/y := by
          calc _ ≤ N^6*N*(1/N^16) := by
                rw [hrd]
                gcongr
            _ = 1/N^9 := by field_simp
            _ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hN)
            _ ≤ _ := hNy
        gcongr
  have e₇ : χ/(4*Real.pi)*|V k₁ - V k₂| ≤
      2*K₅*(N^4/y) + K₆*(N^6*Z*|k-k'| + 5*(N^4/y)) := by
    have h₁ : 0 < χ/(4*Real.pi) := by positivity
    rw [← abs_of_pos h₁,← abs_mul,mul_sub]
    have h₂ := abs_sub_le (χ/(4*Real.pi)*V k₁) m₁ (χ/(4*Real.pi)*V k₂)
    have h₃ := abs_sub_le m₁ m₂ (χ/(4*Real.pi)*V k₂)
    rw [abs_sub_comm m₂] at h₃
    have h₄ : K₆*(N^6*Z*|k₁-k₂| + N^4/y) ≤ K₆*(N^6*Z*|k-k'| + 5*(N^4/y)) :=
      mul_le_mul_of_nonneg_left ((add_le_add_left e₆ _).trans_eq (by ring)) hK₆
    exact (h₂.trans (add_le_add e₁ (h₃.trans (add_le_add (e₃.trans h₄) e₂)))).trans_eq (by ring)
  have e₈ : |V k₁ - V k₂| ≤
      4*Real.pi/χ*(2*K₅*(N^4/y) + K₆*(N^6*Z*|k-k'| + 5*(N^4/y))) := by
    rw [div_mul_eq_mul_div] at e₇ ⊢
    rw [le_div_iff₀ hχ]
    rw [div_le_iff₀ (by positivity)] at e₇
    linarith
  have hx : 0 ≤ N^6*Z*|k-k'| := by positivity
  have hz : 0 ≤ N^4/y := by positivity
  obtain ⟨x,hxd⟩ : ∃ x, x = N^6*Z*|k-k'| := ⟨_,rfl⟩
  obtain ⟨z,hzd⟩ : ∃ z, z = N^4/y := ⟨_,rfl⟩
  rw [← hxd] at e₈ hx ⊢
  rw [← hzd] at e₄ e₅ e₈ hz hK₅ ⊢
  have hzp : 0 < z := by rw [hzd]; positivity
  have hK₅' : 0 ≤ K₅ := nonneg_of_mul_nonneg_left hK₅ hzp
  have e₉ : |V k - V k'| ≤
      2*(32*C/χ)*z + 4*Real.pi/χ*(2*K₅*z + K₆*(x + 5*z)) + 2*(32*C/χ)*z := by
    have h₁ := abs_sub_le (V k) (V k₁) (V k')
    have h₂ := abs_sub_le (V k₁) (V k₂) (V k')
    linarith
  refine e₉.trans ?_
  have hCχ : 0 ≤ 32*C/χ*x := by positivity
  have h₁ : 0 ≤ 4*Real.pi/χ*(K₅*x) := by positivity
  have h₂ : 0 ≤ 4*Real.pi/χ*(K₆*x) := by positivity
  have h₃ : 0 ≤ 4*Real.pi/χ*(K₆*z) := by positivity
  linarith [show (4*(32*C/χ)+4*Real.pi/χ*(2*K₅+6*K₆))*(z+x) =
    4*(32*C/χ)*z + 4*(32*C/χ*x) + 4*Real.pi/χ*(2*K₅*z + K₆*(x + 5*z)) +
      2*(4*Real.pi/χ*(K₅*x)) + 5*(4*Real.pi/χ*(K₆*x)) + 4*Real.pi/χ*(K₆*z) by ring]

/-- The error of the comparison of the two squares on a hat. Here `w` is the mean of the first
square and `z` the mean of the second one, both divided by two. -/
private lemma square_scale {χ Kv K₃ V₀ C h k D V V₁ L N y w z ε : ℝ} (hχ : 0 < χ) (hKv : 0 ≤ Kv)
    (hK₃ : 0 ≤ K₃) (hV₀ : 0 ≤ V₀) (hC : 0 ≤ C) (hN : 1 ≤ N) (hy : 1 ≤ y) (hh : h = 1/N^64)
    (hk : 1/N^16 ≤ |k|) (hD : D^2 ≤ k^2) (hV : 0 ≤ V) (hVv : V ≤ Kv*(N^4*y))
    (hV₁ : V₁ ≤ N^6*V₀) (hL : L ≤ 32*C/χ*N^12)
    (hε : ε = 6*(h*k^2*(K₃*(N^4/y^4))))
    (a₁ : |2*Real.pi*w - h*(χ*(D^2/2*V))| ≤ h*(χ*(h*(2*|k| *V₁ + k^2*L))))
    (a₂ : |2*w - 2*z| ≤ (1+y^2)*(4*ε) + 2*w/y^2) :
    |w - z| ≤ h*k^2*((24*K₃ + (χ*Kv+χ*(2*V₀)+32*C))*(N^4/y)) := by
  have hπ := Real.pi_gt_three
  have hN₀ : 0 < N := by linarith
  have hyp : 0 < y := by linarith
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hk₀ : 0 < |k| := lt_of_lt_of_le (by positivity) hk
  have hkk : k^2 = |k|^2 := (sq_abs k).symm
  have hk₂ : 0 < k^2 := by rw [hkk]; positivity
  have hNy : 1 ≤ N^4*y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hy
  have b₁ : D^2/2*V ≤ k^2*(Kv*(N^4*y)) := by
    calc _ ≤ k^2*V := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg D]) hV
      _ ≤ _ := by gcongr
  have b₂ : h*(2*|k| *V₁) ≤ k^2*(2*V₀) := by
    have h₁ : h*N^6 ≤ |k| := by
      refine le_trans ?_ hk
      rw [hh,one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ hN (by norm_num)
    calc _ ≤ h*(2*|k| *(N^6*V₀)) := by gcongr
      _ = (h*N^6)*|k| *(2*V₀) := by ring
      _ ≤ |k| *|k| *(2*V₀) := by gcongr
      _ = _ := by rw [hkk]; ring
  have b₃ : h*(k^2*L) ≤ k^2*(32*C/χ) := by
    have h₁ : h*N^12 ≤ 1 := by
      rw [hh,one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hN (by norm_num))
    calc _ ≤ h*(k^2*(32*C/χ*N^12)) := by gcongr
      _ = k^2*(32*C/χ)*(h*N^12) := by ring
      _ ≤ k^2*(32*C/χ)*1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨Kw,hKw⟩ : ∃ K, K = χ*Kv+χ*(2*V₀)+32*C := ⟨_,rfl⟩
  have hKw₀ : 0 ≤ Kw := by rw [hKw]; positivity
  have b₄ : 2*Real.pi*w ≤ h*k^2*(Kw*(N^4*y)) := by
    have h₁ := (abs_le.mp a₁).2
    have h₂ : h*(χ*(D^2/2*V)) + h*(χ*(h*(2*|k| *V₁ + k^2*L))) ≤
        h*(χ*(k^2*(Kv*(N^4*y)))) + h*(χ*(k^2*(2*V₀) + k^2*(32*C/χ))) := by
      rw [mul_add h]
      gcongr
    have h₃ : h*(χ*(k^2*(2*V₀) + k^2*(32*C/χ))) = h*k^2*(χ*(2*V₀)+32*C) := by field_simp
    have h₄ : h*k^2*(χ*(2*V₀)+32*C) ≤ h*k^2*((χ*(2*V₀)+32*C)*(N^4*y)) := by
      have : 0 ≤ χ*(2*V₀)+32*C := by positivity
      gcongr
      exact le_mul_of_one_le_right this hNy
    rw [hKw]
    linarith [show h*k^2*((χ*Kv+χ*(2*V₀)+32*C)*(N^4*y)) =
      h*(χ*(k^2*(Kv*(N^4*y)))) + h*k^2*((χ*(2*V₀)+32*C)*(N^4*y)) by ring]
  have b₅ : w ≤ h*k^2*(Kw*(N^4*y)) := by
    have h₁ : 0 ≤ h*k^2*(Kw*(N^4*y)) := by positivity
    rcases le_total 0 w with h₂ | h₂
    · refine le_trans ?_ b₄
      exact le_mul_of_one_le_left h₂ (by linarith)
    · exact h₂.trans h₁
  have b₆ : w/y^2 ≤ h*k^2*(Kw*(N^4/y)) := by
    rw [div_le_iff₀ (by positivity)]
    refine b₅.trans (le_of_eq ?_)
    field_simp
  have b₇ : (1+y^2)*(2*ε) ≤ h*k^2*(24*K₃*(N^4/y)) := by
    have h₁ : 1+y^2 ≤ 2*y^2 := by linarith [one_le_pow₀ hy (n := 2)]
    have h₂ : N^4/y^2 ≤ N^4/y :=
      div_le_div_of_nonneg_left (by positivity) hyp (le_self_pow₀ hy two_ne_zero)
    calc _ ≤ 2*y^2*(2*ε) := by
          have : 0 ≤ ε := by rw [hε]; positivity
          gcongr
      _ = h*k^2*(24*K₃*(N^4/y^2)) := by rw [hε]; field_simp; ring
      _ ≤ _ := by gcongr
  rw [← hKw]
  have h₁ : |2*w - 2*z| = 2*|w-z| := by rw [← mul_sub,abs_mul,abs_two]
  rw [h₁,mul_div_assoc] at a₂
  linarith [show h*k^2*((24*K₃+Kw)*(N^4/y)) =
    h*k^2*(24*K₃*(N^4/y)) + h*k^2*(Kw*(N^4/y)) by ring]

/-- The tenth power of the total length of two pairs of lists. -/
private lemma length_scale {c q x : ℝ} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : (1+(a₁+b₁:ℝ))^10 ≤ 3*(q*(c*x^6)^10)) (h₂ : (1+(a₂+b₂:ℝ))^10 ≤ 3*(q*(c*x^6)^10)) :
    (1+(((a₁+b₁)+(a₂+b₂):ℕ):ℝ))^10 ≤ 2^10*(6*(q*c^10))*x^60 := by
  obtain ⟨p,hp⟩ : ∃ p : ℝ, p = 1+(a₁+b₁:ℝ) := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r : ℝ, r = 1+(a₂+b₂:ℝ) := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := by rw [hp]; positivity
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  rw [← hp] at h₁
  rw [← hr] at h₂
  have h₃ : (1+(((a₁+b₁)+(a₂+b₂):ℕ):ℝ)) ≤ p+r := by
    rw [hp,hr]; push_cast; linarith
  have h₄ : (p+r)^10 ≤ 2^10*(p^10+r^10) := by
    have hp₁ : 0 ≤ p^10 := by positivity
    have hr₁ : 0 ≤ r^10 := by positivity
    rcases le_total p r with h | h
    · calc _ ≤ (2*r)^10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
        _ = 2^10*r^10 := mul_pow _ _ _
        _ ≤ _ := by linarith
    · calc _ ≤ (2*p)^10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
        _ = 2^10*p^10 := mul_pow _ _ _
        _ ≤ _ := by linarith
  refine (pow_le_pow_left₀ (by positivity) h₃ 10).trans (h₄.trans ?_)
  calc _ ≤ 2^10*(3*(q*(c*x^6)^10) + 3*(q*(c*x^6)^10)) := by gcongr
    _ = _ := by ring

/-- The Lipschitz constant of the pair form, up to the time `N³`. -/
private lemma slope_scale {C χ N u : ℝ} (hC : 0 ≤ C) (hχ : 0 < χ) (hN : 1 ≤ N) (hu : 0 ≤ u)
    (huN : u ≤ N^3) : 5*(2*C/χ*(1+u)^(2+2)) ≤ 32*(5*C)/χ*N^12 := by
  have h₁ : 1+u ≤ 2*N^3 := by
    have : 1 ≤ N^3 := one_le_pow₀ hN
    linarith
  calc _ ≤ 5*(2*C/χ*(2*N^3)^4) := by gcongr
    _ = _ := by ring

/-- **The pair form and a mass, at one momentum.** The vector `z` represents the two phases `P₁` and
`P₂`, which are close to the time evolution at the times `s` and `u` on a hat. -/
private lemma pair_centre {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ι ι' : Type*} {R : ι → H →L[ℂ] H} {R' : ι' → H →L[ℂ] H} {E E' : Equilibrium H}
    {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} (A : Model E R ρ) (A' : Model E' R' ρ)
    (hs : A'.space = A.space) (B : Charge E) {e : H} (he : B.q = e) (Dt : Transform ρ e) {C : ℝ}
    (hC : 0 ≤ C) (htemp : E.Tempered B.j C 2) {P₁ P₂ : X → ℂ} (m₁ : Measurable P₁)
    (m₂ : Measurable P₂) (n₁ : ∀ x, ‖P₁ x‖ = 1) (n₂ : ∀ x, ‖P₂ x‖ = 1) {z : H}
    (hmem : z ∈ cyclicSpace ρ e) (hnorm : ∀ᵐ x ∂cyclicLaw ρ e,
      ‖A'.delta x*coeff Dt z x‖ = ‖(1 - P₁ x) + Complex.I*(1 - P₂ x)‖)
    {χ N y s u k h V₀ K₀ K₃ K₃' K₄ K₅ : ℝ} (hχd : χ = B.correlation.χ) (hV₀ : 0 ≤ V₀)
    (hK₀ : 0 ≤ K₀) (hK₃ : 0 ≤ K₃) (hK₃' : K₃' = 24*K₃ + (χ*K₀+χ*(2*(4*V₀))+32*(5*C)))
    (hK₄ : K₄ = 4*V₀+32*(5*C)/χ+K₃') (hK₅ : K₅ = 5/2*K₃'+K₄*(85*χ+75)) (hN : 1 ≤ N) (hy : 1 ≤ y)
    (hyN : y ≤ N) (hhd : h = 1/N^64) (hhπ : h ≤ Real.pi) (hhk : 8*h ≤ |k|)
    (hsu : 0 ≤ s) (hu : s ≤ u) (huN : u ≤ N^3) (hk : 1/N^16 ≤ |k|) (hk₂ : |k| ≤ Real.pi)
    (hsize : B.spectrum.pair k s u ≤ K₀*(N^4*y))
    (hcrude : ∀ k, B.spectrum.pair k s u ≤ (N^3)^2*(4*V₀))
    (d₁ : ∫ w, (A.bump k h w:ℝ)*‖A.time s w - P₁ w‖^2 ∂cyclicLaw ρ e ≤
      6*(h*k^2*(K₃*(N^4/y^4))))
    (d₂ : ∫ w, (A.bump k h w:ℝ)*‖A.time u w - P₂ w‖^2 ∂cyclicLaw ρ e ≤
      6*(h*k^2*(K₃*(N^4/y^4)))) :
    |χ/(4*Real.pi)*B.spectrum.pair k s u - A'.mass k h z/2/h| ≤ K₅*(N^4/y) := by
  subst he
  have hfin : IsFiniteMeasure (cyclicLaw ρ B.q) := by unfold cyclicLaw; infer_instance
  have hN₀ : 0 < N := by linarith
  have hχ : 0 < χ := by rw [hχd]; exact B.correlation.χ_pos
  have hh₀ : 0 < h := by rw [hhd]; positivity
  have hK₃'₀ : 0 ≤ K₃' := by rw [hK₃']; positivity
  have hvar := A.hat_pair B hC htemp hcrude hh₀ hhπ (by linarith : h ≤ |k|) hsu hu
  have hLN := slope_scale hC hχ hN (hsu.trans hu) huN
  rw [← hχd] at hvar
  obtain ⟨L,hL⟩ : ∃ L, L = 5*(2*C/χ*(1+u)^(2+2)) := ⟨_,rfl⟩
  rw [← hL] at hvar hLN
  have hJordan := Kpz.Transport.Dk_ge_abs_jordan hk₂
  have h2π : 7/11 ≤ 2/Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d4]
  have hDk : 7/11*|k| ≤ Dk k := (mul_le_mul_of_nonneg_right h2π (abs_nonneg _)).trans hJordan
  have hDh : 4*h ≤ Dk k := by linarith
  have hsq := square_change (μ := cyclicLaw ρ B.q)
    (W := fun w => (A.bump k h w:ℝ)) (measurable_subtype_coe.comp (A.bump_measurable k h))
    (fun w => NNReal.coe_nonneg _) (fun w => by exact_mod_cast A.bump_le_one hh₀ w)
    (A.time s).continuous.measurable (A.time u).continuous.measurable m₁ m₂
    (A.time_norm s) (A.time_norm u) n₁ n₂ (s := y^2) (by positivity) d₁ d₂
  have hgrad := A'.mass_gradient Dt hh₀ hhπ (by linarith : h ≤ Dk k) hmem
    (f := fun w => A'.delta w*coeff Dt z w) (ae_of_all _ fun _ => rfl)
  have hint : ∫ w, (A'.bump k h w:ℝ)*‖A'.delta w*coeff Dt z w‖^2 ∂cyclicLaw ρ B.q =
      ∫ w, (A.bump k h w:ℝ)*‖(1 - P₁ w) + Complex.I*(1 - P₂ w)‖^2 ∂cyclicLaw ρ B.q := by
    refine integral_congr_ae (hnorm.mono fun w hw => ?_)
    simp only
    rw [hw,Model.bump_congr hs]
  rw [hint] at hgrad
  obtain ⟨a,ha⟩ : ∃ a, a = (∫ w, (A.bump k h w:ℝ)*
    ‖(1 - A.time s w) + Complex.I*(1 - A.time u w)‖^2 ∂cyclicLaw ρ B.q)/2 := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, q = (∫ w, (A.bump k h w:ℝ)*
    ‖(1 - P₁ w) + Complex.I*(1 - P₂ w)‖^2 ∂cyclicLaw ρ B.q)/2 := ⟨_,rfl⟩
  have ha' : ∫ w, (A.bump k h w:ℝ)*‖(1 - A.time s w) + Complex.I*(1 - A.time u w)‖^2
      ∂cyclicLaw ρ B.q = 2*a := by rw [ha]; ring
  have hq' : ∫ w, (A.bump k h w:ℝ)*‖(1 - P₁ w) + Complex.I*(1 - P₂ w)‖^2
      ∂cyclicLaw ρ B.q = 2*q := by rw [hq]; ring
  rw [← ha] at hvar
  rw [ha',hq'] at hsq
  rw [hq'] at hgrad
  have hm₀ : 0 ≤ A'.mass k h z := A'.mass_nonneg _ _ _
  have hdiff := square_scale (Kv := K₀) (V₀ := 4*V₀) (C := 5*C) (y := y) hχ hK₀ hK₃
    (by positivity) (by positivity) hN hy hhd hk (Dk_sq_le k)
    (B.spectrum.pair_bounds k s u).1 hsize (le_of_eq (by ring)) hLN rfl hvar hsq
  rw [← hK₃'] at hdiff
  refine centre_scale (V₀ := 4*V₀) (C := 5*C) (t := N^3) (W := a) (Q := q) hχ (by positivity)
    hK₃'₀ (by positivity) hN (by linarith) hy hyN hk₂ hk hhd hK₄ hK₅
    (by positivity) le_rfl hLN (by positivity) hDk (Dk_sq_le k)
    (B.spectrum.pair_bounds k s u).1 (hcrude k) rfl hvar hdiff ?_ ?_
  · have h₁ : q - Dk k^2*(A'.mass k h z/2) = (2*q - Dk k^2*A'.mass k h z)/2 := by ring
    rw [h₁,abs_div,abs_two,div_le_iff₀ two_pos]
    refine hgrad.trans ?_
    have h₂ : 3*h*Dk k*A'.mass k h z ≤ 3*h*|k| *A'.mass k h z := by
      gcongr; exact Dk_le_abs k
    linarith
  · have h₁ := (abs_le.mp hgrad).1
    have h₂ : 3*h*Dk k*A'.mass k h z ≤ 3/4*(Dk k^2*A'.mass k h z) := by
      have h₃ : 4*h*Dk k ≤ Dk k*Dk k := mul_le_mul_of_nonneg_right hDh (Dk_nonneg k)
      have h₄ := mul_le_mul_of_nonneg_right h₃ hm₀
      linarith [show Dk k*Dk k*A'.mass k h z = Dk k^2*A'.mass k h z by ring]
    linarith

/-- One minus a damped cosine is between zero and two. -/
lemma RowSum.distance_bounds {d : ℕ} {Ω : Type*} {G : RowIndex d → Ω → ℂ → ℂ}
    (hu : ∀ i w (u : ℝ), ‖G i w u‖ = 1) {b : RowIndex d × ℝ → ℝ} (w : Ω) (θ : ℝ) :
    0 ≤ 1 - Real.exp (-RowSum.lossOf G b w)*Real.cos θ ∧
      1 - Real.exp (-RowSum.lossOf G b w)*Real.cos θ ≤ 2 := by
  have h : 0 ≤ RowSum.lossOf G b w :=
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (RowSum.lossAt_bounds hu w z).1
  have h₁ : |Real.exp (-RowSum.lossOf G b w)*Real.cos θ| ≤ 1 := by
    rw [abs_mul,Real.abs_exp]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.exp_le_one_iff.mpr (by linarith))
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows}
  {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}

section Hat
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The mean of a hat with one minus the damped cosine is at most the integral over an interval. -/
lemma hat_distance {O : RowIndex d × ℝ → g.form.H →L[ℂ] g.form.H}
    (A : Model g.equilibrium O ρ) {G : RowIndex d → Ω → ℂ → ℂ}
    (hu : ∀ i w (u : ℝ), ‖G i w u‖ = 1)
    (hm : Measurable fun z : Ω × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2)
    {b : RowIndex d × ℝ → ℝ} (hb : Measurable b) {θ : Ω → ℝ} (hθ : Measurable θ)
    {k h : ℝ} (hh : 0 < h) :
    ∫ w, (A.bump k h w:ℝ)*(1 - Real.exp (-RowSum.lossOf G b w)*
      Real.cos (θ w - RowSum.phaseOf G b w)) ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤
    ∫ w in A.interval k (2*h), (1 - Real.exp (-RowSum.lossOf G b w)*
      Real.cos (θ w - RowSum.phaseOf G b w)) ∂cyclicLaw ρ (cellCharge hS D hc g v) := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    unfold cyclicLaw; infer_instance
  obtain ⟨f,hf⟩ : ∃ f : Ω → ℝ, f = fun w => 1 - Real.exp (-RowSum.lossOf G b w)*
    Real.cos (θ w - RowSum.phaseOf G b w) := ⟨_,rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact measurable_const.sub ((measurable_weighted _ hb.abs
      (RowSum.lossAt_measurable hm)).neg.exp.mul (hθ.sub (measurable_weighted _ hb
        (RowSum.phase_measurable hm))).cos)
  have hfb (w) : 0 ≤ f w ∧ f w ≤ 2 := by rw [hf]; exact RowSum.distance_bounds hu w _
  have hfi : Integrable f (cyclicLaw ρ (cellCharge hS D hc g v)) :=
    (integrable_const (2:ℝ)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hfb w).1]; exact (hfb w).2)
  change ∫ w, (A.bump k h w:ℝ)*(fun w => 1 - Real.exp (-RowSum.lossOf G b w)*
    Real.cos (θ w - RowSum.phaseOf G b w)) w ∂_ ≤ ∫ w in _, (fun w => 1 -
      Real.exp (-RowSum.lossOf G b w)*Real.cos (θ w - RowSum.phaseOf G b w)) w ∂_
  rw [← hf,← integral_indicator (A.interval_measurable _ _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (NNReal.coe_nonneg _) (hfb w).1)
    (hfi.indicator (A.interval_measurable _ _)) (ae_of_all _ fun w => ?_)
  simp only
  by_cases hx : A.bump k h w = 0
  · rw [hx,NNReal.coe_zero,zero_mul]
    exact Set.indicator_nonneg (fun w _ => (hfb w).1) _
  · have hmem : w ∈ A.interval k (2*h) := by
      have := A.bump_support hh hx
      change ‖_‖ ≤ 2*h/2
      linarith
    rw [Set.indicator_of_mem hmem]
    exact mul_le_of_le_one_left (hfb w).1 (by exact_mod_cast A.bump_le_one hh w)

end Hat

/-- The part of the density with bounded rapidities consists of admissible rows. -/
lemma TimeWeight.density_admissible (ϑ : TimeWeight F T hc κ) {Cut : Cutoff}
    {D₀ T₀ N M U t γ : ℝ} (hD₀ : 0 ≤ D₀) (hM : 2 ≤ M) (ht : 0 ≤ t)
    (hband : BandBound M D₀ 1 (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 Cut M))
    (hadm : ∀ s u : ℝ, M-1 ≤ s → s ≤ 2*M+1 → |u| ≤ U →
      s ≤ 3*N ∧ γ ≤ angle s u ∧ T₀ ≤ s*angle s u^18) :
    Measurable (ϑ.density Cut M U t) ∧ Integrable (ϑ.density Cut M U t) (rowMeasure d) ∧
    (∀ z, ϑ.density Cut M U t z ≠ 0 → Admissible T₀ N γ z.1 z.2) ∧
    (RowSum.intensity (ϑ.density Cut M U t):ℝ) ≤ t*((3*d*Real.pi)*D₀/M^(2+1)) := by
  have hbb := hband.low (U := U) (by linarith) hD₀
  have hbmass := hbb.mass hM hD₀
  refine ⟨hbb.measurable.const_mul t,hbmass.1.const_mul t,fun z hz => ?_,?_⟩
  · have h₁ : low U (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 Cut M) z ≠ 0 :=
      right_ne_zero_of_mul hz
    have h₂ : |z.2| ≤ U := by
      by_contra h₃
      exact h₁ (by unfold low; rw [ite_eq_right h₃])
    have h₃ : Fusion.width z.1 ∈ Set.Icc (M-1) (2*M+1) := by
      by_contra h₄
      exact h₁ (hbb.support z h₄)
    exact hadm _ _ h₃.1 h₃.2 h₂
  · change ∫ z, |t*low U (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 Cut M) z| ∂rowMeasure d ≤ _
    simp only [abs_mul,abs_of_nonneg ht]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbmass.2 ht

/-- The size of the pair form up to the time `N³`. -/
lemma motion_size (hF : Canonical hS D F) (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ) (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {C : ℝ} (hC : 0 ≤ C) (htemp : Y.E.Tempered B.j C 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ N y s u k : ℝ, 1 ≤ N → (1+Real.log N)^14 ≤ y → 0 ≤ s → s ≤ N^3 → 0 ≤ u →
      u ≤ N^3 → |k| ≤ Real.pi → B.spectrum.pair k s u ≤ K*(N^4*y) := by
  obtain ⟨Kv,hKv,hvar⟩ := motion_variance hF hT hκ ϑ X hv hR he Y B hB hC htemp
  obtain ⟨c,hc₀⟩ : ∃ c, c = 4+|Fusion.width site|+|ϑ.J| := ⟨_,rfl⟩
  have hw := abs_nonneg (Fusion.width site)
  have hJ₀ := abs_nonneg ϑ.J
  have hc₄ : 4 ≤ c := by rw [hc₀]; linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  refine ⟨4*(Kv*(c^4*(1+Real.log c)^14)),by positivity,
    fun N y s u k hN hlog hs hsN hu huN hk => ?_⟩
  have hN₀ : 0 < N := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have h₁ (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ N^3) :
      B.spectrum.variance k t ≤ Kv*(c^4*(1+Real.log c)^14)*(N^4*y) := by
    have hc₁ : 1 ≤ c := by linarith
    refine (hvar k (c*N) t hk ?_ ?_ ht₀ ?_ ?_).trans ?_
    · exact hc₄.trans (le_mul_of_one_le_right (by linarith) hN)
    · have : Fusion.width site ≤ c := by rw [hc₀]; linarith [le_abs_self (Fusion.width site)]
      exact this.trans (le_mul_of_one_le_right (by linarith) hN)
    · refine ht.trans ?_
      rw [mul_pow]
      calc N^3 ≤ N^4 := pow_le_pow_right₀ hN (by norm_num)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc₁)
    · rw [mul_pow]
      have : |ϑ.J| ≤ c^3 := by
        refine le_trans ?_ (le_self_pow₀ hc₁ (by norm_num : 3 ≠ 0))
        rw [hc₀]; linarith
      exact mul_le_mul this ht ht₀ (by positivity)
    · rw [Real.log_mul (by linarith) hN₀.ne']
      have h₂ : 1+(Real.log c+Real.log N) ≤ (1+Real.log c)*(1+Real.log N) := by
        linarith [mul_nonneg hlc hlN]
      have h₃ : (1+(Real.log c+Real.log N))^14 ≤ (1+Real.log c)^14*y := by
        calc _ ≤ ((1+Real.log c)*(1+Real.log N))^14 := pow_le_pow_left₀ (by positivity) h₂ 14
          _ = (1+Real.log c)^14*(1+Real.log N)^14 := mul_pow _ _ _
          _ ≤ _ := by gcongr
      calc _ ≤ Kv*((c*N)^4*((1+Real.log c)^14*y)) := by gcongr
        _ = _ := by ring
  have h₂ := (B.spectrum.pair_bounds k s u).2
  linarith [h₁ s hs hsN,h₁ u hu huN]

/-- The pair form at two momenta, for a given spectral model of the translations, of the rows and
of the time evolution. -/
lemma model_pair (hF : Canonical hS D F) (hE : IsExterior hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {C : ℝ} (hC : 0 ≤ C) (htemp : Y.E.Tempered B.j C 2)
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}
    (A : Model g.equilibrium (X.family hv).operators ρ)
    (A₂ : Model Y.E (X.family hv).operators ρ) (hspace : A₂.space = A.space) :
    ∃ (Q : ℕ) (K y₀ : ℝ), 0 < K ∧ 2 ≤ y₀ ∧ ∀ N y s u k k' : ℝ, y₀ ≤ y → y^Q ≤ N →
      (1+Real.log N)^14 ≤ y → 0 ≤ s → s ≤ u → u ≤ N^3 → |k| ≤ Real.pi → |k'| ≤ Real.pi →
        |B.spectrum.pair k s u - B.spectrum.pair k' s u| ≤ K*(N^4/y + N^6*y^Q*|k-k'|) := by
  have hbump (k h : ℝ) : A₂.bump k h = A.bump k h := Model.bump_congr hspace k h
  have hfin : IsFiniteMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    unfold cyclicLaw; infer_instance
  obtain ⟨Dt⟩ := transform_exists ρ he
  obtain ⟨ω,hωm,hω⟩ := A₂.frequency Dt (Y.core _)
  obtain ⟨Cut⟩ : Nonempty Cutoff := ⟨smoothCutoff⟩
  obtain ⟨K₁,hK₁,hdist⟩ := interval_distance (ρ := ρ) hF hT hκ ϑ X hv hR he Cut 64 40
  obtain ⟨D₀,hD₀,hband⟩ := ϑ.density_bound Cut
  obtain ⟨Z,hZ⟩ := exterior_rows hE X
  have hop : (Z.family hv).operators = (X.family hv).operators := by
    funext i
    change (Z.rows.cut i.1 i.2).T = (X.cut i.1 i.2).T
    rw [hZ]
  obtain ⟨A',hs',hG⟩ := model_transport hop A (rowPhase_model A Dt)
  obtain ⟨T₀,P,hreg⟩ := lists_regular Z hv (Fin 4)
  obtain ⟨K₂,hK₂,hreg⟩ := hreg 66
  obtain ⟨y₀,hy₀,hscale⟩ := scale_admissible T₀ (Fusion.width site)
  obtain ⟨V₀,hV₀,hVb⟩ := B.spectrum.variance_bounded
  obtain ⟨K₀,hK₀₀,hsize⟩ := motion_size hF hT hκ ϑ X hv hR he Y B hB hC htemp
  obtain ⟨χ,hχd⟩ : ∃ χ, χ = B.correlation.χ := ⟨_,rfl⟩
  have hχ : 0 < χ := by rw [hχd]; exact B.correlation.χ_pos
  obtain ⟨J,hJ⟩ : ∃ J, J = ‖(ϑ.J:ℂ)‖ := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := by rw [hJ]; exact norm_nonneg _
  -- the constants of the comparison
  obtain ⟨K₃,hK₃⟩ : ∃ K₃, K₃ = K₁*(8*(J+3)+2) := ⟨_,rfl⟩
  have hK₃₀ : 0 < K₃ := by rw [hK₃]; positivity
  obtain ⟨K₃',hK₃'⟩ : ∃ K, K = 24*K₃ + (χ*K₀+χ*(2*(4*V₀))+32*(5*C)) := ⟨_,rfl⟩
  have hK₃'₀ : 0 < K₃' := by rw [hK₃']; positivity
  obtain ⟨K₄,hK₄⟩ : ∃ K₄, K₄ = 4*V₀+32*(5*C)/χ+K₃' := ⟨_,rfl⟩
  have hK₄₀ : 0 < K₄ := by rw [hK₄]; positivity
  obtain ⟨K₅,hK₅⟩ : ∃ K₅, K₅ = 5/2*K₃'+K₄*(85*χ+75) := ⟨_,rfl⟩
  have hK₅₀ : 0 < K₅ := by rw [hK₅]; positivity
  obtain ⟨c₁,hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1+3*d*Real.pi*D₀ := ⟨_,rfl⟩
  have hc₁₀ : 1 ≤ c₁ := by rw [hc₁]; exact le_add_of_nonneg_right (by positivity)
  have hmc : 0 < momentConstant 10 := by unfold momentConstant; positivity
  obtain ⟨c₂,hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2^10*(6*(momentConstant 10*c₁^10)) := ⟨_,rfl⟩
  have hc₂₀ : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨K₆,hK₆⟩ : ∃ K₆, K₆ = K₂*c₂*400^P := ⟨_,rfl⟩
  have hK₆₀ : 0 < K₆ := by rw [hK₆]; positivity
  refine ⟨4*(32*P+461),4*(32*(5*C)/χ)+4*Real.pi/χ*(2*K₅+6*K₆),y₀,by positivity,hy₀,?_⟩
  intro N y s u k k' hy hyN hlog hs hu huN hk hk'
  have hy₂ : 2 ≤ y := hy₀.trans hy
  have hy₁ : 1 ≤ y := by linarith
  have hyp : 0 < y := by linarith
  obtain ⟨x,hxd⟩ : ∃ x, x = y^4 := ⟨_,rfl⟩
  have hyx : y ≤ x := by rw [hxd]; exact le_self_pow₀ hy₁ (by norm_num)
  have hx₁ : 1 ≤ x := hy₁.trans hyx
  have hxp : 0 < x := by linarith
  have hxQ (q : ℕ) (hq : q ≤ 32*P+461) : x^q ≤ N := by
    rw [hxd,← pow_mul]
    exact (pow_le_pow_right₀ hy₁ (Nat.mul_le_mul_left 4 hq)).trans hyN
  obtain ⟨hM₈,hMw,hMN,hMU,hγN,hγ₁,hadm⟩ := hscale N x (hy.trans hyx) (hxQ 400 (by omega))
  have hxN₁ : x ≤ N := by simpa using hxQ 1 (by omega)
  have hyN₁ : y ≤ N := hyx.trans hxN₁
  have hN₂ : 2 ≤ N := hy₂.trans hyN₁
  have hN₁ : 1 ≤ N := by linarith
  have hN₀ : 0 < N := by linarith
  have hlogx : (1+Real.log N)^14 ≤ x := hlog.trans hyx
  have hu₀ : 0 ≤ u := hs.trans hu
  have hsN : s ≤ N^3 := hu.trans huN
  have hNx : N^4/x ≤ N^4/y := div_le_div_of_nonneg_left (by positivity) hyp hyx
  obtain ⟨h,hhd⟩ : ∃ h, h = 1/N^64 := ⟨_,rfl⟩
  obtain ⟨r,hrd⟩ : ∃ r, r = 1/N^16 := ⟨_,rfl⟩
  obtain ⟨hh₀,hr₀,hhr,hr₁⟩ := scale_widths hN₂ hhd hrd
  have hhπ : h ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨G,hGd⟩ : ∃ G, G = rowPhase A Dt := ⟨_,rfl⟩
  rw [← hGd] at hG
  obtain ⟨b,hb⟩ : ∃ b : ℝ → RowIndex d × ℝ → ℝ, b = fun t => ϑ.density Cut (N/x^2) (N*x^6) t :=
    ⟨_,rfl⟩
  have hden (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ N^3) : Measurable (b t) ∧
      Integrable (b t) (rowMeasure d) ∧
      (∀ z, b t z ≠ 0 → Admissible T₀ N (1/(20*x^16)) z.1 z.2) ∧
      1+(RowSum.intensity (b t):ℝ) ≤ c₁*x^6 := by
    obtain ⟨e₁,e₂,e₃,e₄⟩ := ϑ.density_admissible hD₀.le (by linarith) ht₀
      (hband (N/x^2) (by linarith)) hadm
    rw [hb]
    refine ⟨e₁,e₂,e₃,?_⟩
    have h₁ : (RowSum.intensity (ϑ.density Cut (N/x^2) (N*x^6) t):ℝ) ≤ 3*d*Real.pi*D₀*x^6 := by
      refine e₄.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
      exact intensity_arith hN₀.ne' hxp.ne'
    have h₂ : 1 ≤ x^6 := one_le_pow₀ hx₁
    rw [hc₁,add_mul,one_mul]; linarith
  have hchord₀ (k : ℝ) : 0 ≤ chordSup k (2*h) := by
    have := (add_nonneg (norm_nonneg (k : AddCircle (2*Real.pi))) (by positivity : 0 ≤ 2*h)).trans
      (chordSup_ge k (by positivity : 0 < 2*h) (by linarith))
    exact nonneg_of_mul_nonneg_right this (by positivity)
  obtain ⟨e,hed⟩ : ∃ e : ℝ → ℝ, e = fun k => h*k^2*(K₃*(N^4/x)) := ⟨_,rfl⟩
  have hepos (k : ℝ) (hk₁ : 2*r ≤ |k|) : 0 < e k := by
    have : k ≠ 0 := by rintro rfl; rw [abs_zero] at hk₁; linarith
    rw [hed]; positivity
  -- the distance of the time evolution from the phases of the rows
  have hdis (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ N^3) (k : ℝ) (hk₁ : 2*r ≤ |k|) :
      2*∫ w, (A.bump k h w:ℝ)*(1 - Real.exp (-RowSum.lossOf G (b t) w)*
        Real.cos (t*ω w - RowSum.phaseOf G (b t) w)) ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤
          2*e k := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (hat_distance A hG.unit hG.measurable (hden t ht₀ ht).1 (hωm.const_mul t) hh₀).trans ?_
    have hda := hdist A Dt (N := N) (k₀ := k) (ℓ := 2*h) (M := N/x^2) (U := N*x^6) (t := t)
      (by rw [hhd]; field_simp; norm_num) (by linarith) (by linarith) hMw hMN hMU ht₀ ω
      (Y.isFrequency A₂ Dt hω)
    rw [← hGd,← hJ] at hda
    have hσ : chordSup k (2*h) ≤ 2*|k| := (chordSup_le (by positivity)).trans (by linarith)
    have har := hda.trans (resolution_arith hK₁.le hJ₀ hx₁ (hxQ 2 (by omega)) ht₀ ht hh₀.le
      (hchord₀ k) hσ (by positivity) hlogx (by rw [← hrd]; linarith))
    rw [hb,hed,hK₃]
    exact har
  -- lists of rows that are good at two momenta
  have hlist (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ N^3) (k₁ k₂ : ℝ) (hk₁ : 2*r ≤ |k₁|)
      (hk₂ : 2*r ≤ |k₂|) : ∃ L M : List (RowIndex d × ℝ),
        (∀ i ∈ L, Admissible T₀ N (1/(20*x^16)) i.1 i.2) ∧
        (∀ i ∈ M, Admissible T₀ N (1/(20*x^16)) i.1 i.2) ∧
        (1+(L.length+M.length:ℝ))^10 ≤ 3*(momentConstant 10*(c₁*x^6)^10) ∧
        ∫ w, (A.bump k₁ h w:ℝ)*‖A₂.time t w - listPhase G L M w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤ 6*e k₁ ∧
        ∫ w, (A.bump k₂ h w:ℝ)*‖A₂.time t w - listPhase G L M w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤ 6*e k₂ := by
    obtain ⟨d₁,d₂,d₃,d₄⟩ := hden t ht₀ ht
    have hm (k : ℝ) : Measurable fun w => (A.bump k h w:ℝ) :=
      measurable_subtype_coe.comp (A.bump_measurable k h)
    obtain ⟨L,M,h₁,h₂,h₃,h₄,h₅⟩ := good_lists (μ := cyclicLaw ρ (cellCharge hS D hc g v))
      hG.unit hG.measurable d₁ d₂ ⟨site⟩ (hωm.const_mul t) (hm k₁)
      (fun w => NNReal.coe_nonneg _) (fun w => by exact_mod_cast A.bump_le_one hh₀ w) (hm k₂)
      (fun w => NNReal.coe_nonneg _) (fun w => by exact_mod_cast A.bump_le_one hh₀ w)
      (mul_pos two_pos (hepos k₁ hk₁)) (mul_pos two_pos (hepos k₂ hk₂)) 10
      (hdis t ht₀ ht k₁ hk₁) (hdis t ht₀ ht k₂ hk₂)
    have hτ (k : ℝ) : ∫ w, (A.bump k h w:ℝ)*‖A₂.time t w - listPhase G L M w‖^2
        ∂cyclicLaw ρ (cellCharge hS D hc g v) = ∫ w, (A.bump k h w:ℝ)*
          ‖Complex.exp ((t*ω w:ℝ)*Complex.I) - listPhase G L M w‖^2
            ∂cyclicLaw ρ (cellCharge hS D hc g v) := by
      refine integral_congr_ae ((hω t).mono fun w hw => ?_)
      simp only
      rw [← hw]
      push_cast; rfl
    refine ⟨L,M,fun i hi => d₃ i (h₁ i hi),fun i hi => d₃ i (h₂ i hi),h₃.trans ?_,?_,?_⟩
    · gcongr
    · rw [hτ]; exact h₄.trans (le_of_eq (by ring))
    · rw [hτ]; exact h₅.trans (le_of_eq (by ring))
  have hcrude (k : ℝ) : B.spectrum.pair k s u ≤ (N^3)^2*(4*V₀) := by
    have h₂ := (B.spectrum.pair_bounds k s u).2
    have h₃ : s^2*V₀ ≤ (N^3)^2*V₀ := by gcongr
    have h₄ : u^2*V₀ ≤ (N^3)^2*V₀ := by gcongr
    linarith [hVb s k,hVb u k]
  obtain ⟨L,hL⟩ : ∃ L, L = 5*(2*C/χ*(1+u)^(2+2)) := ⟨_,rfl⟩
  have hL₀ : 0 ≤ L := by rw [hL]; positivity
  have hLN : L ≤ 32*(5*C)/χ*N^12 := by rw [hL]; exact slope_scale hC hχ hN₁ hu₀ huN
  have hlip (k l : ℝ) : |B.spectrum.pair k s u - B.spectrum.pair l s u| ≤ |k-l| *L := by
    rw [hL,hχd]; exact B.pair_lipschitz hC htemp k l hs hu
  have hcentre (k₁ k₂ : ℝ) (hk₁ : 2*r ≤ |k₁|) (hk₁' : |k₁| ≤ Real.pi) (hk₂ : 2*r ≤ |k₂|)
      (hk₂' : |k₂| ≤ Real.pi) : ∃ m₁ m₂ : ℝ,
      |χ/(4*Real.pi)*B.spectrum.pair k₁ s u - m₁| ≤ K₅*(N^4/y) ∧
      |χ/(4*Real.pi)*B.spectrum.pair k₂ s u - m₂| ≤ K₅*(N^4/y) ∧
      |m₁ - m₂| ≤ K₆*(N^6*x^(32*P+61)*|k₁-k₂| + N^4/y) := by
    obtain ⟨L₁,M₁,l₁,l₂,l₃,l₄,l₅⟩ := hlist s hs hsN k₁ k₂ hk₁ hk₂
    obtain ⟨L₂,M₂,n₁,n₂,n₃,n₄,n₅⟩ := hlist u hu₀ huN k₁ k₂ hk₁ hk₂
    obtain ⟨hmem,hnorm⟩ := pair_vector A' Dt hG L₁ M₁ L₂ M₂
    obtain ⟨z,hz⟩ : ∃ z, z = ∑ j, pairWeight j • wordSpin (fun i => (Z.family hv).R i.1 i.2)
      (fun i => (Z.family hv).b i.1 i.2) (pairList L₁ M₁ L₂ M₂ j) := ⟨_,rfl⟩
    rw [← hz] at hmem hnorm
    have hone (k : ℝ) (hk₁ : 2*r ≤ |k|) (hk₂ : |k| ≤ Real.pi)
        (d₁ : ∫ w, (A.bump k h w:ℝ)*‖A₂.time s w - listPhase G L₁ M₁ w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤ 6*e k)
        (d₂ : ∫ w, (A.bump k h w:ℝ)*‖A₂.time u w - listPhase G L₂ M₂ w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤ 6*e k) :
        |χ/(4*Real.pi)*B.spectrum.pair k s u - A'.mass k h z/2/h| ≤ K₅*(N^4/y) := by
      refine pair_centre A₂ A' (hs'.trans hspace.symm) B hB Dt hC htemp
        (listPhase_measurable hG.measurable L₁ M₁) (listPhase_measurable hG.measurable L₂ M₂)
        (listPhase_unit hG.unit L₁ M₁) (listPhase_unit hG.unit L₂ M₂) hmem hnorm hχd hV₀ hK₀₀.le
        hK₃₀.le hK₃' hK₄ hK₅ hN₁ hy₁ hyN₁ hhd hhπ (by linarith) hs hu huN
        (by rw [← hrd]; linarith) hk₂ (hsize N y s u k hN₁ hlog hs hsN hu₀ huN hk₂) hcrude ?_ ?_
      · rw [hbump]; rw [hed,hxd] at d₁; exact d₁
      · rw [hbump]; rw [hed,hxd] at d₂; exact d₂
    refine ⟨_,_,hone k₁ hk₁ hk₁' l₄ n₄,hone k₂ hk₂ hk₂' l₅ n₅,?_⟩
    have hadm' (j : Fin 4) (i) (hi : i ∈ pairList L₁ M₁ L₂ M₂ j) :
        Admissible T₀ N (1/(20*x^16)) i.1 i.2 := by
      rcases mem_pairList hi with h | h | h | h
      exacts [l₁ i h,l₂ i h,n₁ i h,n₂ i h]
    have hmass := hreg N (1/(20*x^16)) hN₂ hγN hγ₁ (pairList L₁ M₁ L₂ M₂) pairWeight
      ((L₁.length+M₁.length) + (L₂.length+M₂.length)) pairWeight_norm
      (pairList_length L₁ M₁ L₂ M₂) hadm' A' (k := k₁) (k' := k₂) hh₀ hhπ z hz
    have hlen : (1+(((L₁.length+M₁.length) + (L₂.length+M₂.length):ℕ):ℝ))^10 ≤ c₂*x^60 := by
      rw [hc₂]; exact length_scale l₃ n₃
    refine (mass_scale (δ := k₁-k₂) hK₂.le (Nat.cast_nonneg _) hx₁ hN₁ hlogx (hxQ 60 (by omega))
      hlen hhd hK₆ hxN₁ ?_).trans ?_
    · refine le_trans ?_ hmass
      rw [← sub_div,abs_div,abs_two]
      exact half_le_self (abs_nonneg _)
    · gcongr
  have hfinal := regular_scale (V := fun k => B.spectrum.pair k s u) (C := 5*C) (K₅ := K₅)
    (Z := x^(32*P+61)) hχ (by positivity) hK₆₀.le hy₁ hN₁ (by positivity) (hxQ (32*P+61) (by omega))
    hyN₁ hrd hr₀ hr₁ hL₀ hLN hlip hcentre hk hk'
  refine hfinal.trans ?_
  have hZ₁ : x^(32*P+61) ≤ y^(4*(32*P+461)) := by
    rw [hxd,← pow_mul]; exact pow_le_pow_right₀ hy₁ (by omega)
  gcongr

/-- **The pair form at two momenta.** -/
theorem motion_pair (hF : Canonical hS D F) (hE : IsExterior hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {C : ℝ} (hC : 0 ≤ C) (htemp : Y.E.Tempered B.j C 2) :
    ∃ (Q : ℕ) (K y₀ : ℝ), 0 < K ∧ 2 ≤ y₀ ∧ ∀ N y s u k k' : ℝ, y₀ ≤ y → y^Q ≤ N →
      (1+Real.log N)^14 ≤ y → 0 ≤ s → s ≤ u → u ≤ N^3 → |k| ≤ Real.pi → |k'| ≤ Real.pi →
        |B.spectrum.pair k s u - B.spectrum.pair k' s u| ≤ K*(N^4/y + N^6*y^Q*|k-k'|) := by
  obtain ⟨Ω,_,_,_,ρ,A,A₂,hspace,-⟩ := Y.realize hv
  let : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  exact model_pair hF hE hT hκ ϑ X hv hR he Y B hB hC htemp A A₂ hspace

/-- **The variance at two momenta.** -/
theorem motion_regular (hF : Canonical hS D F) (hE : IsExterior hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {C : ℝ} (hC : 0 ≤ C) (htemp : Y.E.Tempered B.j C 2) :
    ∃ (Q : ℕ) (K y₀ : ℝ), 0 < K ∧ 2 ≤ y₀ ∧ ∀ N y t k k' : ℝ, y₀ ≤ y → y^Q ≤ N →
      (1+Real.log N)^14 ≤ y → 0 ≤ t → t ≤ N^3 → |k| ≤ Real.pi → |k'| ≤ Real.pi →
        |B.spectrum.variance k t - B.spectrum.variance k' t| ≤
          K*(N^4/y + N^6*y^Q*|k-k'|) := by
  obtain ⟨Q,K,y₀,hK,hy₀,h⟩ := motion_pair hF hE hT hκ ϑ X hv hR he Y B hB hC htemp
  refine ⟨Q,K,y₀,hK,hy₀,fun N y t k k' hy hyN hlog ht htN hk hk' => ?_⟩
  have h₁ := h N y t t k k' hy hyN hlog ht le_rfl htN hk hk'
  rw [Spectrum.pair_same,Spectrum.pair_same,← mul_sub,abs_mul,abs_two] at h₁
  linarith [abs_nonneg (B.spectrum.variance k t - B.spectrum.variance k' t)]

end Kpz.ThermalPressure.Kernel
