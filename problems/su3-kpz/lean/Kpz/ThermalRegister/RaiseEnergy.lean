import Kpz.ThermalRegister.NeutralEstimate

/-!
# Energy in the raising directions

On degree k below one quarter of the width the raising energy
is at least sk/2. Constants from the Levi weights only affect
the width at which this estimate starts.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

variable (D : LeviBranch A B x s Γ δ ω ρ₀ R)
  (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
  (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
  (hr : ρ₀ ⬝ᵥ ω = 0) (hl : WeightLine A s x H)

namespace LeviBranch

include D hω hg hb hw hr hl

lemma neutral_line (a : Fin N) : neutral A B x a * H = ((s*x a:ℝ):ℂ) • H := by
  have ht := D.top hω hg hl
  have hz := D.raise_null hω hg hb hw ht
  have hm (a : Fin N) : ip H (neutral A B x a * H) = s*x a := by
    have he := hl.mean a
    rw [← sum_parts hb A x a,add_mul,add_mul,hz,zero_add,ip_add_right,
      ip_comm _ ((up A B x a)ᴴ*H),ip_left,conjTranspose_conjTranspose,hz] at he
    simpa [ip,pairing] using he
  have hq : ∑ b, hn (neutral A B x b * H)^2 = s^2*(x ⬝ᵥ x) := by
    rw [frame_energy,quadratic_neutral A hw,D.neutral_top hω hg hr ht,
      ip_scale',ip_self,hl.norm,mul_one]
  have hv (a : Fin N) :
      hn (neutral A B x a * H - ((s*x a:ℝ):ℂ) • H)^2 =
        hn (neutral A B x a * H)^2 - s^2*(x a*x a) := by
    rw [sq_sub,ip_scale',ip_comm,hm,hn_smul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,hl.norm]
    ring
  have hh := single_le_sum (s:=univ)
    (f:=fun a => hn (neutral A B x a * H - ((s*x a:ℝ):ℂ) • H)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  conv_rhs at hh => simp only [hv,sum_sub_distrib,← Finset.mul_sum,hq,dotProduct,sub_self]
  exact sub_eq_zero.mp (hn_eq_zero (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))

omit D hω hg hr hl in
lemma raising_identity (h : degree A s x * W = (k:ℂ) • W) :
    2 * (∑ a, hn (up A B x a * W)^2) =
      N*A.cT*hn W^2 - ip W (quadratic A (zeroMetric B x) * W) -
        S.𝔤.Cadj/2 * ((s*(x ⬝ᵥ x)-k)*hn W^2) := by
  have ht : A.act x * W = ((s*(x ⬝ᵥ x)-k:ℝ):ℂ) • W := by
    rw [degree,sub_mul,smul_mul_assoc,Matrix.one_mul] at h
    rw [Complex.ofReal_sub,sub_smul,← h,sub_sub_cancel]
  rw [frame_energy,← ip_scale',← smul_mul_assoc,Complex.ofReal_ofNat,
    quadratic_raising hb A hw,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    Matrix.one_mul,ht,ip_sub',ip_sub',ip_scale',ip_scale',ip_scale',ip_self]

lemma leading :
    N*A.cT = s^2*(x ⬝ᵥ x) + S.𝔤.Cadj/2*(s*(x ⬝ᵥ x)) := by
  have ht := D.top hω hg hl
  have hr₁ := raising_identity hb hw (k:=0) (W:=H) (s:=s) (by
    rw [ht,Complex.ofReal_zero,zero_smul])
  rw [D.neutral_top hω hg hr ht,ip_scale',ip_self,hl.norm] at hr₁
  simp only [D.raise_null hω hg hb hw ht,hn,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero] at hr₁
  linarith

theorem raising_lower (h : degree A s x * W = (k:ℂ) • W)
    (hk : 0 ≤ k) (hk' : 4*k ≤ s) (hs : 4*leviRadius Γ ρ₀ ≤ s) :
    s*k/2 * hn W^2 ≤ ∑ a, hn (up A B x a * W)^2 := by
  have hu := D.neutral_upper hω hg hr h
  have ht := raising_identity hb hw h
  rw [D.leading hω hg hb hw hr hl] at ht
  have ha : 0 ≤ S.𝔤.Cadj*k*hn W^2 := mul_nonneg (mul_nonneg S.𝔤.Cadj_pos.le hk) (sq_nonneg _)
  have hb' := mul_le_mul_of_nonneg_right hk' (mul_nonneg hk (sq_nonneg (hn W)))
  have hc := mul_le_mul_of_nonneg_right hs (mul_nonneg hk (sq_nonneg (hn W)))
  linarith only [ha,hb',hc,hu,ht]

end LeviBranch

end Casimir

end Kpz.ThermalRegister
