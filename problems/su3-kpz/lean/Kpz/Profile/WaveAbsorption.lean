import Kpz.Profile.WaveGate
import Kpz.Profile.WaveRapidity

/-!
# Absorption at real rapidities

Suppose that an auxiliary representation has a sector decomposition and
a supersolution of the first-step inequalities at zero rapidity. Scaling
the supersolution by the reciprocal off-diagonal factor gives both
forward and backward absorption, with the same cost.
-/
noncomputable section
open Real Matrix
open scoped Kronecker
namespace Kpz.Profile

open Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre

lemma diluted_supersolution {α : Type} [Fintype α] {j : α} {p q m : α → ℝ} {a : ℝ}
    (hp : ∑ l, p l = 1) (hq : ∑ l, q l = 1)
    (h : ∀ l, j ≠ l → q l = a*p l) (ha : 0 < a)
    (hm : 1 + ∑ l, p l*m l ≤ m j) :
    1 + ∑ l, q l*(m l/a) ≤ m j/a := by
  have he : ∑ l, q l*(m j-m l) = a*∑ l, p l*(m j-m l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h' : j = l
    · simp [h']
    rw [h l h',mul_assoc]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,hq,one_mul] at he
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ ha,he]
  rw [← mul_sub,mul_comm (1:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hm) ha.le

variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
variable {F : LaxData S ι} {s : ℕ}

lemma real_rapidity_equivariant (F : LaxData S ι) (s : ℕ) (u : ℝ) (b : Fin N) :
    F.R s u * ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) =
      ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) * F.R s u :=
  Rof_comm_of (F.aux s) _ _ _ _ _ (Xof_comm_E (F.aux s) b)

variable [NeZero d]

/-- At nonzero rapidity the mean absorption time grows by (1+u²/W)².
The same length works for the adjoint gate. -/
theorem real_rapidity_absorption [Nonempty (ι s)] (hF : F.R1) (hs : 1 ≤ s) (u : ℝ)
    (P : LaxData.Sectors (F.aux s).T) (m : Fin (P.k+1) → ℝ)
    (hm0 : m 0 = 0) (hm : ∀ j, 0 ≤ m j)
    (hsup : ∀ j, j ≠ 0 → 1 + ∑ l, LaxData.pjl (F.R s 0) (P.P j) (P.P l)*m l ≤ m j)
    {M : ℝ} (hM : ∀ j, m j ≤ M) :
    let G := laxGate F hF s hs u
    let L := 2*(M/rapidityRatio (F.W s) u ^ 2)+1
    G.Absorbs (√2) (log 2/2) L ∧ (inverseGate G).Absorbs (√2) (log 2/2) L := by
  intro G L
  let a := rapidityRatio (F.W s) u ^ 2
  have ha : 0 < a := pow_pos (rapidityRatio_pos (hF s hs).1 _) _
  have h (H : Gate (ι s) d)
      (hJ : ∀ b, H.R * ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) =
        ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) * H.R)
      (hP : ∀ j l, j ≠ l → LaxData.pjl H.R (P.P j) (P.P l) =
        a * LaxData.pjl (F.R s 0) (P.P j) (P.P l)) :
      H.Absorbs (√2) (log 2/2) L := by
    refine absorbs_of_supersolution P H hJ (fun j => m j/a) (by rw [hm0,zero_div])
      (fun j => div_nonneg (hm j) ha.le) ?_
      (fun j => div_le_div_of_nonneg_right (hM j) ha.le)
    intro j hj
    exact diluted_supersolution (pjl_row_one P (F.R s 0) (laxGate F hF s hs 0).unit_right j)
      (pjl_row_one P H.R H.unit_right j) (hP j) ha (hsup j hj)
  refine ⟨h G (real_rapidity_equivariant F s u) (fun _ _ => real_rapidity_transition hF hs u P),
    h (inverseGate G) ?_ (fun _ _ => inverse_rapidity_transition hF hs u P)⟩
  intro b
  change (F.R s u)ᴴ * _ = _ * (F.R s u)ᴴ
  rw [real_gate_inverse,Matrix.neg_mul,Matrix.mul_neg,real_rapidity_equivariant]

open Kpz.Setting

lemma TracialDecay.increase {B : Hs d →L[ℂ] Hs d} {C L L' : ℝ}
    (h : TracialDecay B C L) (hC : 0 ≤ C) (hL : 0 < L) (hl : L ≤ L') :
    TracialDecay B C L' := by
  refine ⟨h.translation,h.contraction,h.centered,?_⟩
  intro r X hr hx hn b
  refine (h.decay r X hr hx hn b).trans ?_
  rw [neg_div,neg_div]
  gcongr

/-- The two orientations use a common localization length. -/
structure TwoSidedRow {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : Gate α d) (L : ℝ) : Prop where
  positive : 0 < L
  forward : TracialDecay G.Trow (√2) L
  adjoint : TracialDecay G.TrowA (√2) L
  tracial : G.Trow ∈ unitary (Hs d →L[ℂ] Hs d)
  fibre : ∀ k : ℝ, G.Tf k ∈ unitary (Kf d →L[ℂ] Kf d)

lemma twoSidedRow_of_absorption {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : Gate α d} {L c L' : ℝ} (ha : G.Absorbs (√2) c L)
    (ha' : (inverseGate G).Absorbs (√2) c L) (hc : 0 < c) (hL : 0 < L) (hl : L/c ≤ L') :
    TwoSidedRow G L' := by
  have hC : 0 < √2 := by positivity
  have hp := div_pos hL hc
  exact ⟨hp.trans_le hl,(tracial_decay_forward ha hC.le).increase hC.le hp hl,
    (tracial_decay_adjoint ha' hC.le).increase hC.le hp hl,
    tracial_unitary ha ha' hc hL,fibre_unitary ha ha' hC hc hL⟩

/-- Uniform real-rapidity extension of the zero-rapidity sector estimate
for a Lax family. In particular there is no small-rapidity condition. -/
theorem lax_real_localization [∀ s, Nonempty (ι s)] (hF : F.R1) (h5 : F.R5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (hs : 1 ≤ s) (u : ℝ),
      TwoSidedRow (laxGate F hF s hs u) (C*Lsec s*(1+u^2/F.W s)^2) := by
  obtain ⟨_,A,hA⟩ := h5
  have hlog : 0 < log 2/2 := by have := log_pos (show (1:ℝ)<2 by norm_num); positivity
  have ha : 0 ≤ A := by
    obtain ⟨_,_,_,hm0,_,_,hb⟩ := hA 1 le_rfl
    have h := hb 0
    rw [hm0,mul_assoc] at h
    exact (mul_nonneg_iff_of_pos_right (zero_lt_one.trans_le (one_le_Lsec le_rfl))).mp h
  refine ⟨(2*A+1)/(log 2/2),by positivity,?_⟩
  intro s hs u
  obtain ⟨P,_,m,hm0,hm,hsup,hM⟩ := hA s hs
  have hM' (j) : m j ≤ A*Lsec s := by
    rw [Lsec,← mul_assoc]
    exact hM j
  obtain ⟨h,h'⟩ := real_rapidity_absorption hF hs u P m hm0 hm hsup hM'
  have hW := (hF s hs).1
  have h₁ := one_le_Lsec hs
  have h₂ : 1 ≤ (1+u^2/F.W s)^2 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  apply twoSidedRow_of_absorption h h' hlog (by have := rapidityRatio_pos hW u; positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  have he : (rapidityRatio (F.W s) u ^ 2)⁻¹ = (1+u^2/F.W s)^2 := by
    rw [rapidityRatio,← inv_pow,inv_div]
    congr 1
    field_simp
    exact add_comm _ _
  rw [div_eq_mul_inv _ (rapidityRatio _ _ ^ 2),he]
  linarith only [one_le_mul_of_one_le_of_one_le h₁ h₂]

end Kpz.Profile
