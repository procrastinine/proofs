import Kpz.ModeExclusion.LastSite
import Kpz.Profile.ScatterGaugeInnovation
import Kpz.LaxFamily.PermCoherent
import Kpz.CurrentBound.Schur

/-!
# A scalar increment from a rectangular row

The scalar pairs each fresh generator with the corresponding auxiliary
charge transported through its past. Loss of the register gives its exact
norm. Against two spin letters, the charge channel supplies one geometric
factor for every intervening site.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


def past (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) (x : ℤ) :=
  (R.realGate S hS ha.le ha₁ u).bn (R.action q) (x-1)

lemma past_support (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) (x : ℤ) :
    past hS R ha₁ ha q u x ∈ HL (Set.Iic (x-1)) :=
  Gate.bn_mem _ _

lemma past_zero (ht : trace q = 0) (u : ℝ) (x : ℤ) : (past hS R ha₁ ha q u x) 0 = 0 :=
  bn_centered _ (R.trace_action_zero ha.le ht) _

lemma past_norm (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) (x : ℤ) :
    ‖past hS R ha₁ ha q u x‖^2 = chi q * rowVariance d a s := by
  rw [past,bn_translate,LinearIsometryEquiv.norm_map]
  exact (congrArg (fun t : ℝ => t^2) (Contact.cut_norm S hS R ha₁ ha hh ht u)).trans
    (action_norm R ha S.two_le hh ht)

def pastLinear (u : ℝ) (x : ℤ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Hs d where
  toFun := fun q => past hS R ha₁ ha q u x
  map_add' p q := by rw [past,past,past,map_add,bn_add]
  map_smul' c p := by rw [past,past,map_smul,bn_smul];rfl

lemma past_pair (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) (hxy : x < y) :
    ⟪qv q x,past hS R ha₁ ha q u y⟫_ℂ =
      (((1-1/rowDenom a s u)^(y-x-1).toNat * (chi q * rowVariance d a s / rowDenom a s u) : ℝ):ℂ) := by
  have h := Innovation.charge R S hS ha₁ ha hh ht u
  have hmem : qv q 0 ∈ HL (Set.Iic 0) :=
    HL_mono ((Iv_subset_Iic 0 1).trans (Set.Iic_subset_Iic.2 (by norm_num))) (qv_mem 0)
  rw [past,bn_translate,inner_Sh,Sh_qv,show x + -(y-1) = 0 + -((y-x-1).toNat:ℤ) by omega,
    ← Sh_qv,inner_shift_power h hmem,charge_current_overlap h hh ht,sub_sub_cancel,
    Contact.spectral_real,Contact.trace_of_hermitian_pair (R.action_herm hh) (R.action_herm hh)]
  have e : (Gate.tauA (R.action q * R.action q)).re = chi q * rowVariance d a s := by
    rw [←action_norm R ha S.two_le hh ht,normalizedHS_sq,R.action_herm hh]
  rw [e]
  push_cast
  ring

/-- The sum of the charge pairings, before dividing by the row denominator. -/
def numerator (u : ℝ) (x : ℤ) : Hs d :=
  ∑ b, fresh (S.V.T b) x (past hS R ha₁ ha (S.V.T b) u x)

/-- A scalar density, using the generators with ordinary trace norm squared `1/2`. -/
def increment (u : ℝ) (x : ℤ) : Hs d :=
  ((rowDenom a s u:ℂ)⁻¹) • numerator hS R ha₁ ha u x

lemma last_increment (u : ℝ) (x : ℤ) : Last x (increment hS R ha₁ ha u x) := by
  intro z hz
  rw [increment,numerator,←inner_ew_left,inner_smul_right,inner_sum] at hz
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
  rw [inner_ew_left] at hb
  exact last_fresh (past_support hS R ha₁ ha _ u x) (S.V.trace_T b) _ hb

lemma site_pair (q r : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) :
    ⟪qv q x,qv r x⟫_ℂ = ntr (qᴴ*r) := by
  rw [qv,qv,inner_emb,conjTranspose_loc,loc_mul_loc,trace_loc,ntr]
  rw [pow_one,Fintype.card_fin]
  ring_nf
  have h : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

lemma site_chi (hh : qᴴ = q) (x : ℤ) : ntr (q*q) = (chi q:ℂ) := by
  rw [←inner_qv_qv_self hh x,site_pair,hh]

lemma numerator_norm (u : ℝ) (x : ℤ) :
    ‖numerator hS R ha₁ ha u x‖^2 = n * S.V.cT ^ 2 * rowVariance d a s := by
  have h (b : Fin n) := past_support hS R ha₁ ha (S.V.T b) u x
  rw [numerator,norm_sum_sq_orth]
  · have eq (b : Fin n) : ‖fresh (S.V.T b) x (past hS R ha₁ ha (S.V.T b) u x)‖^2 =
        S.V.cT^2 * rowVariance d a s := by
      have ec : chi (S.V.T b) = S.V.cT := by
        apply Complex.ofReal_injective
        rw [←site_chi (S.V.herm b) x,S.V.trace_orth,ite_eq_left rfl]
      rw [@norm_sq_eq_re_inner ℂ, fresh_inner (h b) (h b),inner_qv_qv_self (S.V.herm b),
        inner_self_eq_norm_sq_to_K]
      change ((chi (S.V.T b):ℂ)*(‖past hS R ha₁ ha (S.V.T b) u x‖:ℂ)^2).re = _
      rw [←Complex.ofReal_pow,past_norm hS R ha₁ ha (S.V.herm b) (S.V.trace_T b),ec]
      simp only [Complex.re_ofReal_mul,Complex.ofReal_re]
      ring
    simp_rw [eq]
    simp [mul_assoc]
  · intro b _ e _ hb
    rw [fresh_inner (h b) (h e),site_pair,S.V.herm,S.V.trace_orth,ite_eq_right hb,zero_mul]

lemma increment_norm (u : ℝ) (x : ℤ) :
    ‖increment hS R ha₁ ha u x‖^2 =
      ((d:ℝ)^2-1) * rowVariance d a s / (4*d^2*rowDenom a s u^2) := by
  obtain ⟨b⟩ : Nonempty (Fin n) := by
    have hn := hS.card
    have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
    exact Fin.pos_iff_nonempty.mp (by exact_mod_cast show (0:ℝ) < n by nlinarith)
  rw [increment,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    numerator_norm,hS.card,hS.cV b]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Kpz.ModeExclusion.Microscopic
