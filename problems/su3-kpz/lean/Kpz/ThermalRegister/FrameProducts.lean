import Kpz.ThermalRegister.FrameRecursion

/-!
# Two sectors on the highest line

Commutators are unchanged when both inputs are centered. The
degree estimate for the first input and the first moment of the
second give a factor of the inverse width for each input in the
squared norm.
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

variable (i : Fin (Sec.k+1))
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
  (ha : 0 < N*A.cT) (ht : ∀ X, degree A s x * X = 0 → H * X = X)
  (hs : 0 < s) (hs' : 4*leviRadius Γ ρ₀ ≤ s) (hc : (x ⬝ᵥ x)*s^2 ≤ N*A.cT)

variable (j : Fin (Sec.k+1))

include D hω hg hl he ha ht hs hc in
lemma centered_moment :
    s * (∑ p, (ip (centered (A:=A) Sec j H p * H)
        (degree A s x * (centered (A:=A) Sec j H p * H)) +
        hn (centered (A:=A) Sec j H p * H)^2)) ≤
      2 * (e j * intensity (A:=A) Sec j) := by
  have h₀ := D.top hω hg hl
  have hp (p : α × α) : ip (centered (A:=A) Sec j H p * H)
        (degree A s x * (centered (A:=A) Sec j H p * H)) =
      ip (Sec.P j (unit p)*H) (degree A s x * (Sec.P j (unit p)*H)) := by
    rw [centered,sub_mul,smul_mul_assoc,Matrix.one_mul,mul_sub,mul_smul_comm,h₀,smul_zero,
      sub_zero,ip_sub,ip_comm (_ • H) (degree A s x * _),ip_left (degree A s x),degree_herm,mul_smul_comm,
      h₀,smul_zero]
    simp [ip,pairing]
  rw [sum_add_distrib]
  simp_rw [hp]
  rw [degree_mean he ha j hl,defect_energy]
  have he' := frame_centered_top D hω hg hl j he ha ht
  have ht' := mean_scaled ha hs hc (eigen_nonneg he j)
  linarith only [mul_le_mul_of_nonneg_left he' hs.le,
    mul_le_mul_of_nonneg_left ht' (intensity_pos (A:=A) Sec j).le]

include D hω hg hb hw hr hl he ha ht hs hs' hc

lemma centered_pair (hi : 1 ≤ e i) :
    s^2 * (∑ q, ∑ p, hn (centered (A:=A) Sec i H p *
      (centered (A:=A) Sec j H q * H))^2) ≤
      4*slope N*(e i*intensity (A:=A) Sec i)*(e j*intensity (A:=A) Sec j) := by
  have hh := sum_le_sum (s:=univ) fun q _ =>
    centered_estimate D hω hg hb hw hr hl i he ha ht hs hs' hc hi
      (centered (A:=A) Sec j H q * H)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  rw [sq,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh hs.le).trans ?_
  have hp := intensity_pos (A:=A) Sec i
  have he' := eigen_nonneg he i
  have hn := slope_bound N
  rw [mul_left_comm s]
  exact (mul_le_mul_of_nonneg_left (centered_moment D hω hg hl he ha ht hs hc j)
    (by positivity)).trans_eq (by ring)

theorem centered_commutator (hi : 1 ≤ e i) (hj : 1 ≤ e j) :
    s^2 * (∑ q, ∑ p, hn (adM (Sec.P i (unit p)) (Sec.P j (unit q)) * H)^2) ≤
      16*slope N*(e i*intensity (A:=A) Sec i)*(e j*intensity (A:=A) Sec j) := by
  have hz (q p : α × α) : adM (Sec.P i (unit p)) (Sec.P j (unit q)) * H =
      centered (A:=A) Sec i H p * (centered (A:=A) Sec j H q * H) -
      centered (A:=A) Sec j H q * (centered (A:=A) Sec i H p * H) := by
    simp only [ad_apply,centered,sub_mul,mul_sub,Matrix.mul_assoc,
      smul_mul_assoc,mul_smul_comm,Matrix.one_mul,smul_sub,smul_smul]
    rw [mul_comm (pairing H (Sec.P i (unit p))) (pairing H (Sec.P j (unit q)))]
    abel
  simp_rw [hz]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ =>
    hn_sub _ _) (sq_nonneg s)).trans
  simp only [sum_add_distrib,← Finset.mul_sum]
  have hv := centered_pair D hω hg hb hw hr hl i he ha ht hs hs' hc j hi
  have hu := centered_pair D hω hg hb hw hr hl j he ha ht hs hs' hc i hj
  rw [sum_comm] at hu
  linarith only [hv,hu]

end Casimir

end Kpz.ThermalRegister
