import Kpz.ThermalRegister.DefectBase

/-!
# A linear bound along the grades

If the squared centered norm is bounded on the preceding grade,
the commutator with the raising operators bounds its increase.
The lower bound on the raising energy absorbs the term containing
the unknown centered norm.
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

def slope (N : ℕ) : ℝ := 8 * N + 8

lemma slope_bound (N : ℕ) : 8 ≤ slope N := by
  unfold slope
  linarith [Nat.cast_nonneg (α:=ℝ) N]

lemma recursion_step {a b m n q r : ℝ}
    (hk : 1 ≤ k) (hs : 0 < s) (ha : 0 ≤ a) (hn : 0 ≤ n) (hb : 8*n ≤ b) (hp : 0 < b)
    (hm : 0 < m) (hr : 0 ≤ r) (hq : s*k/2 * m ≤ q)
    (h : b*s*(r*q) ≤ b*(2*b*a*k*q) + b^2 * (a*q) + n*(s^2*(r*m))) :
    s*r ≤ 2*b*a*(k+1) := by
  have hk' : 0 < k := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h₁ : n*(s^2*(r*m))*k ≤ 2*n*s*r*q := by
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*n*s*r by positivity)]
  have h₂ : (b*k-2*n)*s*r ≤ b^2*a*k*(2*k+1) := by
    apply le_of_mul_le_mul_right _ hq'
    linarith only [mul_le_mul_of_nonneg_right h hk'.le,h₁]
  have h₃ : 0 < b*k - 2*n := by
    nlinarith [mul_le_mul_of_nonneg_left hk hp.le]
  apply le_of_mul_le_mul_left _ h₃
  rw [← mul_assoc]
  refine h₂.trans ?_
  have h₄ : 4*n*(k+1) ≤ b*k := by
    nlinarith [mul_le_mul_of_nonneg_right hb hk'.le]
  linarith only [mul_le_mul_of_nonneg_left h₄ (mul_nonneg hp.le ha)]

variable (i : Fin (Sec.k+1))
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
  (ha : 0 < N*A.cT)

include he ha hw in
lemma slice_step {s : ℝ} {H : Matrix α α ℂ} (hl : Hᴴ=H)
    (hs : 0 < s) {b : ℝ} (hb : 0 < b) (hb' : (8:ℝ)*N ≤ b)
    (hk : 1 ≤ k) (hw' : W≠0) (hW : defect (A:=A) Sec i H * W = (c:ℂ) • W)
    (hq : s*k/2 * hn W^2 ≤ ∑ a, hn (up A B x a * W)^2)
    (h₀ : ∀ a, s * ip (up A B x a * W)
      (defect (A:=A) Sec i H * (up A B x a * W)) ≤
      2*b*(e i*intensity (A:=A) Sec i)*k*hn (up A B x a * W)^2) :
    s*c ≤ 2*b*(e i*intensity (A:=A) Sec i)*(k+1) := by
  have hv : 0 < hn W := lt_of_le_of_ne (hn_nonneg _) (fun h => hw' (hn_eq_zero h.symm))
  have hc : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hv)
    rw [← ip_self,← ip_scale',← hW,← defect_energy]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hd (a : Fin N) :
      b*s*(c*hn (up A B x a * W)^2) ≤
      b*(2*b*(e i*intensity (A:=A) Sec i)*k*hn (up A B x a * W)^2) +
      b^2 * (e i*intensity (A:=A) Sec i * hn (up A B x a * W)^2) +
      s^2 * (c*hn W^2) := by
    have ht := defect_derivative i he ha B hw a hl W hb.le hs.le
    rw [ad_apply,sub_mul,Matrix.mul_assoc,hW,mul_smul_comm,Matrix.mul_assoc,ip_sub',
      ip_scale',ip_self,ip_scale',ip_self] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left (h₀ a) hb.le]
  apply recursion_step hk hs (mul_nonneg (eigen_nonneg he _) (intensity_pos (A:=A) Sec i).le)
    (Nat.cast_nonneg _) hb' hb (sq_pos_of_pos hv) hc hq
  have hh := sum_le_sum (s:=univ) fun a _ => hd a
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  simpa only [← Finset.mul_sum] using hh

end Casimir

end Kpz.ThermalRegister
