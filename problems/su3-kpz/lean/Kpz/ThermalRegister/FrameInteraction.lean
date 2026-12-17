import Kpz.ThermalRegister.FrameProducts

/-!
# Passing from the highest line to arbitrary inputs

The frame channel is scalar on each sector by multiplicity one.
Its scalar fixes the averaged commutator on any input in that
sector. It can equally be read off from the highest line.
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

variable (j : Fin (Sec.k+1)) {z : ℂ}

lemma frame_left_norm (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (X : Matrix α α ℂ) :
    ∑ p, hn (Sec.P i (unit p) * X)^2 = intensity (A:=A) Sec i * hn X^2 := by
  rw [frame_energy,frame_unital,smul_mul_assoc,Matrix.one_mul,ip_scale',ip_self]

lemma frame_right_norm (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (X : Matrix α α ℂ) :
    ∑ p, hn (X * Sec.P i (unit p))^2 = intensity (A:=A) Sec i * hn X^2 := by
  simp only [← ip_self]
  have ht (p : α × α) :
      ip (X * Sec.P i (unit p)) (X * Sec.P i (unit p)) =
      ip X (X * (Sec.P i (unit p) * (Sec.P i (unit p))ᴴ)) := by
    rw [ip_right,Matrix.mul_assoc]
  simp_rw [ht]
  rw [← ip_sum',← Finset.mul_sum,frame_unital_star,mul_smul_comm,Matrix.mul_one,ip_scale']

lemma frame_cross (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) (X Y : Matrix α α ℂ) :
    ∑ p, ip (Sec.P i (unit p) * (X * Y)) (X * (Sec.P i (unit p) * Y)) =
      ip (X * Y) (frame (Sec.P i) X * Y) := by
  rw [frame_apply,Finset.sum_mul,ip_sum']
  exact sum_congr rfl fun p _ => by rw [ip_left]; simp only [Matrix.mul_assoc]

lemma frame_ad (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) (X : Matrix α α ℂ) :
    ∑ p, hn (adM (Sec.P i (unit p)) X)^2 =
      2*intensity (A:=A) Sec i * hn X^2 - 2*ip X (frame (Sec.P i) X) := by
  have h := frame_cross (A:=A) Sec i X 1
  simp only [Matrix.mul_one] at h
  simp only [ad_apply,sq_sub,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,h,
    frame_left_norm,frame_right_norm]
  ring

lemma frame_double (Sec : LaxData.Sectors A.T) (i j : Fin (Sec.k+1))
    (H : Matrix α α ℂ) (h : hn H^2 = 1)
    (hz : ∀ X, frame (Sec.P i) (Sec.P j X) = z • Sec.P j X) :
    ∑ q, ∑ p, hn (adM (Sec.P i (unit p)) (Sec.P j (unit q)) * H)^2 =
      (2*intensity (A:=A) Sec i - 2*z.re) * intensity (A:=A) Sec j := by
  simp only [ad_apply,sub_mul,Matrix.mul_assoc,sq_sub,sum_add_distrib,sum_sub_distrib,
    ← Finset.mul_sum,frame_left_norm,frame_cross,hz,smul_mul_assoc,ip_complex,h]
  rw [sum_comm]
  simp_rw [frame_left_norm]
  rw [← Finset.mul_sum,frame_left_norm,h]
  ring

lemma frame_ad_split (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (X : Matrix α α ℂ) :
    ∑ p, hn (adM (Sec.P i (unit p)) X)^2 =
      ∑ j, ∑ p, hn (adM (Sec.P i (unit p)) (Sec.P j X))^2 := by
  have ht (j : Fin (Sec.k+1)) : ip (Sec.P j X) (frame (Sec.P i) (Sec.P j X)) =
      ip X (Sec.P j (frame (Sec.P i) X)) := by
    have hp : Covariant A (Sec.P j) := Sec.equivariant _
    rw [(sector_covariant Sec i).interchange hp Sec,ip,ip,pairing_proj A,Sec.P_idem]
  simp only [frame_ad,sum_sub_distrib,← Finset.mul_sum,sector_squares,ht,
    ← ip_sum',Sec.sum_apply]

lemma energy_split (Sec : LaxData.Sectors A.T) {e : Fin (Sec.k+1) → ℝ}
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X) (X : Matrix α α ℂ) :
    energy A.T X = ∑ j, e j * hn (Sec.P j X)^2 := by
  have ht := sum_congr (s₁:=univ) (s₂:=univ) rfl fun j _ => sum_inner A _ (he j X)
  rw [← ht,sum_comm]
  simp only [← Sec.P_adM,sector_squares,energy]

end Casimir

end Kpz.ThermalRegister
