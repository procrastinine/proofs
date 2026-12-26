import Kpz.Profile.ScatterOpticalWave
import Kpz.Profile.ScatterOpticalRectangle

/-!
# Retaining the complex phase in the two row overlaps

A contraction commuting with the time evolution stays a contraction
when multiplied by a constant phase. Choosing that phase after taking
the charge and current overlaps gives a norm inequality. Its square
keeps a term of order momentum squared in the optimized lower bound.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate BoundedContinuousFunction ENNReal

namespace Kpz.Profile.Optical

open Kpz.Inputs Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The norm form of the two-parameter inequality. -/
theorem operator_moment_norm {V : ℝ → H →L[ℂ] H} (hV : UGroup V)
    (e : H) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (hcomm : ∀ t, T*V t = V t*T)
    {g : ℂ} (hder : Tendsto (fun t : ℝ => ⟪T e,V t e-e⟫_ℂ/(t:ℂ)) (𝓝[≠] 0) (𝓝 g))
    {S : Measure ℝ} [IsFiniteMeasure S] (hS : ∀ t, charFun S t = ⟪e,V t e⟫_ℂ)
    (hi : Integrable abs S) (b : ℝ) :
    ‖⟪T e,e⟫_ℂ + b*g‖ ≤ ∫ ω, Real.sqrt (1+b^2*ω^2) ∂S := by
  let z := ⟪T e,e⟫_ℂ + b*g
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  let w := z / (‖z‖ : ℂ)
  have hw : ‖w‖ = 1 := by
    rw [show w = z / (‖z‖ : ℂ) from rfl,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  have hp : (conj w * z).re = ‖z‖ := by
    have he : conj w * z = (‖z‖ : ℂ) := by
      unfold w
      rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj']
      have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      field_simp
    rw [he,Complex.ofReal_re]
  have hn : ‖w • T‖ ≤ 1 := by rw [norm_smul,hw,one_mul]; exact hT
  have hc (t : ℝ) : (w • T)*V t = V t*(w • T) := by
    rw [smul_mul_assoc,mul_smul_comm,hcomm t]
  have hd : Tendsto (fun t : ℝ => ⟪(w • T) e,V t e-e⟫_ℂ/(t:ℂ))
      (𝓝[≠] 0) (𝓝 (conj w * g)) := by
    simpa only [smul_apply,inner_smul_left,mul_div_assoc] using
      (hder.const_mul (conj w))
  have hh := operator_moment_dual hV e hn hc hd hS hi b
  rw [smul_apply,inner_smul_left,
    mul_left_comm (b:ℂ) (conj w),←mul_add,hp] at hh
  exact hh

open Kpz.LaxFamily Scatter Cut

/-- A rectangular row contributes its own variance to both overlaps,
while the height modifies the squared normalizing factor. -/
theorem two_rectangular_overlaps (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {a s : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (u b k : ℝ) :
    let z := Complex.exp (-(k:ℂ)*Complex.I)
    let W := rowDenom a s u
    let γ := rowVariance d a s
    let l := 1-1/W
    let g := 2*u*γ/W^2
    ‖1+((γ/W:ℝ):ℂ)*((z-1)/(1-(l:ℂ)*z))+
      (b:ℂ)*(((g*Dk k^2:ℝ):ℂ)*z/(1-(l:ℂ)*z))‖ ≤
        ∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k := by
  intro z W γ l g
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  let R := exteriorRectangle ha s
  let G := R.realGate S hS ha ha₁ u
  let e := ek q k
  let T := G.Tf k
  have hcf (t : ℝ) : charFun (Sk q k) t = ⟪e,(swapBond d).Uf t k e⟫_ℂ := by
    rw [(swapBond d).charFun_Sk ht]
    exact ((swapBond d).inner_ek_Uf ht k t).symm
  have hi := integrable_abs_of_ward (Ik_univ hH h0 ht k) (Sk_ward hH h0 ht k)
  have hG := realGate_sutherland R hS hP ha ha₁ u
  have hk := operator_moment_norm ((swapBond d).uGroup_Uf k) e
    (G.norm_Tf_le k) (G.Tf_Uf (swapBond d) hG.telescopes k)
    (tendsto_weak_deriv_ek hH h0 ht k (T e)) hcf hi b
  obtain ⟨he,hx⟩ := rectangle_overlaps R hS hP ha ha₁ hs hH h0 ht u k
  have hj : conj (ck k * ⟪G.Tf k (ek q k),xk q k⟫_ℂ) =
      ((g*Dk k^2:ℝ):ℂ) * z / (1-(l:ℂ)*z) := by
    have hck : ck k = z-1 := by unfold ck Setting.ph z; congr 2; push_cast; ring
    have hz : (z-1)*conj (z-1) = (Dk k^2:ℝ) := by
      rw [Complex.mul_conj',show ‖z-1‖ = Dk k from norm_z_sub_one k]
      push_cast
      rfl
    change ⟪xk q k,G.Tf k (ek q k)⟫_ℂ = (g:ℂ)*z*(z-1)/(1-(l:ℂ)*z) at hx
    rw [map_mul,inner_conj_symm (xk q k) (G.Tf k (ek q k)),hck,hx,Complex.ofReal_mul,←hz]
    ring
  dsimp only [T,e] at hk
  rw [← Complex.norm_conj,map_add,inner_conj_symm (ek q k) (G.Tf k (ek q k)),
    map_mul,Complex.conj_ofReal,hj] at hk
  change ⟪ek q k,G.Tf k (ek q k)⟫_ℂ = 1+((γ/W:ℝ):ℂ)*((z-1)/(1-(l:ℂ)*z)) at he
  rw [he] at hk
  exact hk

/-- Both overlaps with their relative phase, for every rapidity
and every momentum in the chain. -/
theorem two_overlaps (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u b k : ℝ) :
    let z := Complex.exp (-(k : ℂ)*Complex.I)
    let l := 1-1/Wu s u
    let a := gam d s/Wu s u
    let g := 2*u*gam d s/Wu s u^2
    ‖1+(a:ℂ)*((z-1)/(1-(l:ℂ)*z))+
      (b:ℂ)*(((g*Dk k^2:ℝ):ℂ)*z/(1-(l:ℂ)*z))‖ ≤
        ∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k := by
  simpa only [rowDenom_one,rowVariance_one hd] using
    two_rectangular_overlaps hd hH h0 ht le_rfl (show 1 ≤ d by omega) hs u b k

end Kpz.Profile.Optical
