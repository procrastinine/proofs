import Kpz.ThermalRegister.CutRatios

/-!
# Imaginary time for an operator on the finite interval

One starts the expansion with the entire support inside the first
layer. Its cost grows at most exponentially in the radius, while
the outer layers have the same bounds as for a single site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable {r : ℕ}

def centreSite (n : ℕ) : Fin (edges n+1) := ⟨n+1,by unfold edges; omega⟩

lemma Middle.offset_comm {X : Joint α d (edges n+1)} (h : Middle n r X)
    {j : Fin (edges n+1)} (hj : r < (offset (centreSite n) j).natAbs) : (SU α j).Comm X := by
  simp [offset,centreSite] at hj
  by_cases he : j.val < n+1-r
  · exact h false j he
  · exact h true j (by simp; omega)

lemma Middle.of_offset {X : Joint α d (edges n+1)}
    (h : ∀ j, r < (offset (centreSite n) j).natAbs → (SU α j).Comm X) : Middle n r X := by
  intro b j hj
  apply h j
  cases b <;> simp [offset,centreSite] at hj ⊢ <;> omega

lemma Middle.add {A B : Joint α d (edges n+1)} (ha : Middle n r A) (hb : Middle n r B) :
    Middle n r (A+B) :=
  fun b i hi => (SU α i).comm_add (ha b i hi) (hb b i hi)

variable [NeZero d] (η : Bond d)

lemma restricted_size {m : ℕ} (i : Fin (m+1)) (S : Finset (Fin m)) (r : ℕ) :
    ‖restricted η i S r‖ ≤ r * (2 * ‖η.h‖) := by
  induction r with
  | zero => rw [restricted_zero,norm_zero,Nat.cast_zero,zero_mul]
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have hh := norm_sub_le (restricted η i S r) (restricted η i S r - restricted η i S (r+1))
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add ih (restricted_step_norm η i S r))

/-- Registers may act without restriction. The physical support is
contained within the given radius of a chosen site. -/
def InBall (x : Fin (n+1)) (r : ℕ) (X : Joint α d (n+1)) :=
  ∀ j, r < (offset x j).natAbs → (SU α j).Comm X

section

variable (S : Finset (Fin n)) (t : ℝ) {x : Fin (n+1)}

lemma InBall.shell {X : Joint α d (n+1)} (hx : InBall x r X) (k : ℕ) :
    Commute (siteHom α _ (restricted η x S (r+k+1) -
      restricted η x S (r+k+2))) X := by
  symm
  rw [commutes_site_blocks]
  intro i j
  symm
  rw [restricted_step]
  refine (Commute.sum_left _ _ _ fun a ha => ?_).neg_left
  have ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (mem_inter.mp ha).2
  rw [mem_ballBonds] at h₁ h₂
  exact η.bondF_comm_of (by omega)
    (site_block (hx _ (by simp [offset]; omega)) i j)
    (site_block (hx _ (by simp [offset]; omega)) i j)

def radial (x : Fin (n+1)) (α : Type) [Fintype α] [DecidableEq α] (r k : ℕ) : Joint α d (n+1) :=
  t • siteHom α _ (restricted η x S (r+k))

lemma InBall.layers {X : Joint α d (n+1)} (hx : InBall x r X) :
    Layers (radial η S t x α r) X (4*|t| * ‖η.h‖) where
  step k := by
    rw [radial,radial,← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,
        ← add_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((norm_siteHom _ _).trans (restricted_step_norm η _ _ _)) (abs_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer k := by
    rw [radial,radial,← smul_sub,← map_sub,← add_assoc,← add_assoc]
    exact (hx.shell η S k).smul_left t
  inner k := by
    rw [radial,radial,radial,← smul_sub,← map_sub,← add_assoc,← add_assoc]
    exact (((restricted_comm η x S (r+k)).map (siteHom α _)).smul_left t).smul_right t

lemma InBall.imaginary_norm [Nonempty α] {X : Joint α d (n+1)} (hx : InBall x r X)
    (hr : r ≤ n) :
    ‖imaginary (siteHom α _ (bondEnergy η S)) t X‖ ≤
      2 * (‖X‖ * (Real.exp (4*|t| * ‖η.h‖)^r * localityFactor η t)) := by
  have hs := (hx.layers η S t).bounded (n - r)
  have hz : ‖radial η S t x α r 0‖ ≤ |t| * (r * (2 * ‖η.h‖)) := by
    rw [radial,norm_smul,Real.norm_eq_abs,add_zero]
    exact mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans (restricted_size _ _ _ _))
      (abs_nonneg _)
  rw [radial,Nat.add_sub_of_le hr,restricted_full,imaginary_scale] at hs
  rw [localityFactor,← Real.exp_nat_mul,← Real.exp_add]
  refine hs.trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add_left ?_ _)) (norm_nonneg _)) (by norm_num)
  linarith

end

variable (S : Finset (Fin (edges n))) (t : ℝ)

omit [NeZero d] in
lemma Middle.inBall {X : Joint α d (edges n+1)} (hx : Middle n r X) :
    InBall (centreSite n) r X := fun _ => hx.offset_comm

lemma Middle.shell {X : Joint α d (edges n+1)} (hx : Middle n r X) (k : ℕ) :
    Commute (siteHom α _ (restricted η (centreSite n) S (r+k+1) -
      restricted η (centreSite n) S (r+k+2))) X :=
  hx.inBall.shell η S k

def shells (α : Type) [Fintype α] [DecidableEq α] (r k : ℕ) : Joint α d (edges n+1) :=
  t • siteHom α _ (restricted η (centreSite n) S (r+k))

lemma Middle.layers {X : Joint α d (edges n+1)} (hx : Middle n r X) :
    Layers (shells η S t α r) X (4*|t| * ‖η.h‖) :=
  hx.inBall.layers η S t

lemma Middle.imaginary_norm [Nonempty α] {X : Joint α d (edges n+1)} (hx : Middle n r X)
    (hr : r ≤ edges n) :
    ‖imaginary (siteHom α _ (bondEnergy η S)) t X‖ ≤
      2 * (‖X‖ * (Real.exp (4*|t| * ‖η.h‖)^r * localityFactor η t)) :=
  hx.inBall.imaginary_norm η S t hr

end Auxiliary
end Kpz.ThermalTransport

