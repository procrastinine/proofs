import Kpz.ThermalCorrected.CutLimit
import Kpz.ThermalCorrected.EndBall
import Kpz.ThermalCorrected.PatternRows
import Kpz.ThermalTransport.EndEstimate

/-!
# The Gibbs weight of an end interaction

An interaction between a register and the first sites of a chain changes
the Gibbs weight by a factor near this end. The factor is bounded
uniformly in the size of the register, and it can be computed on a finite
interval up to an exponentially small error.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n w r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    {η : Bond d} {B β t : ℝ}

open Kpz.ThermalState.Amplification SpinMoment

/-- An interaction of a register with the first sites. -/
structure EndTerm (w : ℕ) (X : Joint α d (n+1)) (B : ℝ) : Prop where
  past : Past w X
  herm : Xᴴ = X
  bound : ‖X‖ ≤ B

variable {X Y : Joint α d (n+1)}

lemma EndTerm.zero (hB : 0 ≤ B) : EndTerm w (0 : Joint α d (n+1)) B :=
  ⟨Misses.zero,conjTranspose_zero,by rwa [norm_zero]⟩

lemma EndTerm.nonneg (h : EndTerm w X B) : 0 ≤ B := (norm_nonneg _).trans h.bound

omit [Fintype α] [DecidableEq α] in
lemma shell_after (hr : w ≤ r) :
    After (w+1) (nearH η (0 : Fin (n+1)) (r+1) - nearH η 0 (r+2)) := by
  intro j hj
  have hc : (siteMU j).Comm (bondEnergy η (Kpz.ThermalState.shell (0 : Fin (n+1)) (r+1))) := by
    refine (siteMU j).comm_sum _ fun k hk => ?_
    have ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hk
    rw [mem_ballBonds] at h₁ h₂
    simp only [Fin.val_zero] at h₁ h₂
    exact η.comm_bondF 0 _ j (by omega) (by omega)
  rw [← neg_sub,nearH_step]
  intro u v
  rw [neg_mul,mul_neg,hc u v]

lemma pair_change (X Y : Joint α d (n+1)) (t : ℝ) (r : ℕ) :
    pair η 0 X Y t r - pair η 0 X Y t (r+1) = pair η 0 0 0 t r - pair η 0 0 0 t (r+1) := by
  funext b
  simp only [Pi.sub_apply,pair,← smul_sub,patch_sub]

theorem EndTerm.layers (h : EndTerm (w+1) X B) (h' : EndTerm (w+1) Y B) (t : ℝ) :
    Layers (fun r => direct (pair η 0 X Y t (w+r))) (corner (1 : Joint α d (n+1)))
      (4 * |t| * ‖η.h‖) := by
  have L := pair_layers η 0 (0 : Joint α d (n+1)) 0 t (zero_onSite _) (zero_onSite _)
  have hd (r : ℕ) : direct (pair η 0 X Y t r) - direct (pair η 0 X Y t (r+1)) =
      direct (pair η 0 (0 : Joint α d (n+1)) 0 t r) - direct (pair η 0 0 0 t (r+1)) := by
    rw [← map_sub,← map_sub,pair_change]
  refine ⟨fun r => ?_,fun r => ?_,fun r => ?_⟩
  · change 2*‖direct (pair η 0 X Y t (w+r)) - direct (pair η 0 X Y t (w+r+1))‖ ≤ _
    rw [hd]
    exact L.step (w+r)
  · change Commute (direct (pair η 0 X Y t (w+r+1)) - direct (pair η 0 X Y t (w+r+1+1))) _
    rw [hd]
    exact L.outer (w+r)
  · change Commute _ (direct (pair η 0 X Y t (w+r+1)) - direct (pair η 0 X Y t (w+r+1+1)))
    rw [hd]
    have hp : pair η 0 X Y t (w+r) = pair η 0 0 0 t (w+r) +
        fun b => (-t) • (if b then Y else X) := by
      funext b
      cases b <;> simp [pair,patch,smul_add]
    rw [hp,map_add]
    refine (L.inner (w+r)).add_left ?_
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    have hc : Commute (if b then Y else X) (siteHom α (Cfg d (n+1))
        (nearH η (0 : Fin (n+1)) (w+r+1) - nearH η 0 (w+r+2))) := by
      have ha := shell_after (η:=η) (n:=n) (Nat.le_add_right w r)
      cases b
      · exact commute_past h.past ha
      · exact commute_past h'.past ha
    simp only [Pi.mul_apply,Pi.sub_apply,pair,← smul_sub,patch_sub]
    exact ((hc.smul_left (-t)).smul_right (-t)).eq

/-- Size of the end factor. -/
def endPrice (η : Bond d) (t : ℝ) (w : ℕ) (B : ℝ) := Real.exp (2*(|t| * (2*w*‖η.h‖+B)) +
    2*(4 * |t| * ‖η.h‖)*Real.exp (4 * |t| * ‖η.h‖))

lemma endPrice_pos (B : ℝ) : 0 < endPrice η t w B := Real.exp_pos _

lemma nearH_norm (r : ℕ) : ‖nearH η (0 : Fin (n+1)) r‖ ≤ 2*r*‖η.h‖ := by
  induction r with
  | zero => rw [nearH_zero,norm_zero]; positivity
  | succ r ih =>
    have h := norm_nearH_step η (0 : Fin (n+1)) r
    have h' := norm_le_norm_sub_add (nearH η (0 : Fin (n+1)) (r+1)) (nearH η 0 r)
    push_cast
    linarith

lemma EndTerm.start (h : EndTerm (w+1) X B) (h' : EndTerm (w+1) Y B) (t : ℝ) :
    ‖direct (pair η 0 X Y t (w+0))‖ ≤ |t| * (2*w*‖η.h‖+B) := by
  have hB := (norm_nonneg X).trans h.bound
  refine direct_norm _ (by positivity) fun b => ?_
  rw [pair,norm_smul,Real.norm_eq_abs,abs_neg,patch]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_siteHom _ _).trans (nearH_norm _)) ?_)) (abs_nonneg _)
  cases b
  · exact h.bound
  · exact h'.bound

lemma EndTerm.ratio_norm (h : EndTerm (w+1) X B) (h' : EndTerm (w+1) Y B) [Nonempty α]
    (hr : w ≤ r) : ‖ratio η 0 X Y t r‖ ≤ 2*endPrice η t w B := by
  have k := (h.layers (η:=η) h' t).bounded (r-w)
  rw [Nat.add_sub_cancel' hr,pair_corner,corner_norm,corner_norm,norm_one,one_mul] at k
  refine k.trans ?_
  unfold endPrice
  gcongr
  exact h.start h' _

variable [Nonempty α]

omit [Nonempty α] in
/-- The end factor computed on the first r+1 sites. -/
def endFactor (η : Bond d) (β : ℝ) (X : Joint α d (n+1)) (r : ℕ) := ratio η 0 0 X (-β) r

lemma EndTerm.factor_norm (h : EndTerm (w+1) X B) (hr : w ≤ r) :
    ‖endFactor η β X r‖ ≤ 2*endPrice η (-β) w B := by
  exact (EndTerm.zero h.nonneg).ratio_norm h hr

lemma EndTerm.factor_tail (h : EndTerm (w+1) X B) (hr : w ≤ r) (hn : r ≤ n) :
    ‖relative (free η α n) (free η α n + X) β - endFactor η β X r‖ ≤
      endPrice η (-β) w B * (1/2)^(r-w) := by
  have k := ((EndTerm.zero h.nonneg).layers (η:=η) h (-β)).truncation (show r-w ≤ n-w by omega)
  rw [Nat.add_sub_cancel' hr,Nat.add_sub_cancel' (hr.trans hn),pair_corner,pair_corner,corner_sub,
    corner_norm,corner_norm,norm_one,one_mul] at k
  have he := relative_eq η β (0 : Fin (n+1)) (0 : Joint α d (n+1)) X
  rw [add_zero] at he
  rw [he]
  refine k.trans ?_
  unfold endPrice
  gcongr
  exact (EndTerm.zero h.nonneg).start h _

omit [Nonempty α] in
lemma weight_factor (X : Joint α d (n+1)) :
    weight (free η α n + X) β =
      weight (free η α n) β * relative (free η α n) (free η α n + X) β :=
  (relative_mul _ _ _).symm

omit [Nonempty α] in
lemma EndTerm.factor_past (h : EndTerm (w+1) X B) (hr : w ≤ r) :
    Past (r+1) (endFactor η β X r) := by
  intro j hj a b
  have hn : Commute (patch η 0 (0 : Joint α d (n+1)) r) ((SU α j).E a b) := by
    rw [patch,add_zero,SU_E]
    exact (show Commute _ _ from nearH_away η 0 (by simp [offset]; omega) a b).map (siteHom α _)
  have hx : Commute (patch η 0 X r) ((SU α j).E a b) := by
    have he : patch η 0 X r = patch η 0 0 r + X := by rw [patch,patch,add_zero]
    rw [he]
    exact hn.add_left (h.past j (by omega) a b)
  exact ((commute_weight _ (-β) hn).mul_left (commute_weight _ (- -β) hx)).eq

omit [Nonempty α] in
/-- The end factor has the symmetries of its Hamiltonians. -/
lemma factor_commute {Z : Joint α d (n+1)}
    (h₀ : Commute (siteHom α _ (nearH η (0 : Fin (n+1)) r)) Z) (hX : Commute X Z) :
    Commute (endFactor η β X r) Z := by
  have hn : Commute (patch η 0 (0 : Joint α d (n+1)) r) Z := by rw [patch,add_zero]; exact h₀
  have hx : Commute (patch η 0 X r) Z := h₀.add_left hX
  exact (commute_weight _ (-β) hn).mul_left (commute_weight _ (- -β) hx)

section State
open Renewal Kpz.ThermalState.Block
variable {Θ : Scale (Block.Z η β)}

omit α [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The free density is a multiple of the Gibbs weight. -/
lemma free_state (Θ : Scale (Block.Z η β)) (n : ℕ) :
    Renewal.free η β Θ n 0 n =
      ((law η β Θ).u n * (normalizer (η.HZ 0 n) β)⁻¹) • weight (η.HZ 0 n) β := by
  rw [← smul_smul]
  change _ = _ • freeState η β n
  rw [free_pieces η β Θ,Renewal.free,Finset.smul_sum]
  refine Finset.sum_congr rfl fun js hj => ?_
  have hl := chain_length_of_mem η β hj
  rw [smul_smul,Law.conditioned,mul_div_cancel₀ _ ((law η β Θ).upos n).ne']
  refine congrArg (_ • ·) ?_
  subst hl
  rw [Segment.atLength,dite_eq_left rfl]
  exact padL_self _ _ _

omit [Nonempty α] in
lemma joint_state (Θ : Scale (Block.Z η β)) (X A : Joint α d (n+1)) :
    ntr (siteHom α _ (Renewal.free η β Θ (n+1) 0 (n+1)) *
      (relative (free η α n) (free η α n + X) β * A)) =
    (((law η β Θ).u (n+1) * (normalizer (η.HZ 0 (n+1)) β)⁻¹ : ℝ) : ℂ) *
      ntr (weight (free η α n + X) β * A) := by
  rw [free_state,← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul,← Matrix.mul_assoc]
  refine congrArg (_ * ·) (congrArg (fun Y => ntr (Y * A)) ?_)
  rw [weight_factor]
  exact congrArg (· * _) (weight_hom (siteHom α (Cfg d (n+1))) _ β).symm

/-- Total weight of the chain with the end interaction. -/
def totalWeight (Θ : Scale (Block.Z η β)) (X : Joint α d (n+1)) : ℂ :=
  ntr (siteHom α _ (Renewal.free η β Θ (n+1) 0 (n+1)) *
    relative (free η α n) (free η α n + X) β)

lemma total_eq (hX : Xᴴ = X) : totalWeight Θ X =
    (((law η β Θ).u (n+1) * (normalizer (η.HZ 0 (n+1)) β)⁻¹ : ℝ) : ℂ) *
      (normalizer (free η α n + X) β : ℂ) := by
  have hk : (free η α n + X)ᴴ = free η α n + X := by rw [conjTranspose_add,free_herm,hX]
  have h := joint_state (α:=α) Θ X 1
  rw [Matrix.mul_one,Matrix.mul_one] at h
  rw [totalWeight,h,coe_normalizer hk]

theorem gibbs_state (hX : Xᴴ = X) (A : Joint α d (n+1)) :
    gibbs (free η α n + X) β A = ntr (siteHom α _ (Renewal.free η β Θ (n+1) 0 (n+1)) *
      (relative (free η α n) (free η α n + X) β * A)) / totalWeight Θ X := by
  have hk : (free η α n + X)ᴴ = free η α n + X := by rw [conjTranspose_add,free_herm,hX]
  have h₁ := normalizer_pos (η.HZ_conjTranspose 0 (n+1)) β
  have h₂ := normalizer_pos hk β
  have h₃ := (law η β Θ).upos (n+1)
  rw [joint_state,total_eq hX,← normalizer_gibbs hk,mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (by positivity)),
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h₂.ne')]

lemma normalizer_free (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (n : ℕ) :
    normalizer (free η α n) β = normalizer (η.HZ 0 (n+1)) β := by
  apply Complex.ofReal_injective
  have hs := split_past (α:=α) (a:=0) (A:=weight (η.HZ 0 (n+1)) β) (Z:=1)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) Misses.one
  rw [Matrix.mul_one,ntr_one,mul_one] at hs
  rw [coe_normalizer (free_herm η),coe_normalizer (η.HZ_conjTranspose 0 (n+1)),Auxiliary.free,
    weight_hom (siteHom α (Cfg d (n+1))),hs]

theorem EndTerm.total_lower (h : EndTerm (w+1) X B) (hw : w ≤ n) :
    (law η β Θ).u (n+1) / (2*endPrice η (-β) w B) ≤ ‖totalWeight Θ X‖ := by
  have hk : (free η α n + X)ᴴ = free η α n + X := by rw [conjTranspose_add,free_herm,h.herm]
  have h₁ := normalizer_pos (η.HZ_conjTranspose 0 (n+1)) β
  have h₂ := normalizer_pos hk β
  have h₃ := (law η β Θ).upos (n+1)
  have h₄ := endPrice_pos (η:=η) (t:=-β) (w:=w) B
  have hf := factor_bound (free η α n) (free η α n + X) β hk
  have he := relative_eq η β (0 : Fin (n+1)) X (0 : Joint α d (n+1))
  rw [add_zero] at he
  have hr := h.ratio_norm (η:=η) (t:=-β) (EndTerm.zero h.nonneg) hw
  rw [← he] at hr
  have hq : normalizer (η.HZ 0 (n+1)) β / normalizer (free η α n + X) β ≤
      2*endPrice η (-β) w B := by
    rw [← normalizer_free (η:=η) α n,ThermalState.normalizer,ThermalState.normalizer,mul_div_mul_left _ _
      (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))]
    exact hf.trans hr
  rw [total_eq h.herm,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ h₂] at hq
  have hs := mul_le_mul_of_nonneg_left hq (mul_nonneg h₃.le (inv_nonneg.mpr h₁.le))
  rw [mul_assoc,inv_mul_cancel₀ h₁.ne',mul_one] at hs
  exact hs.trans_eq (by ring)

/-- The thermal average of a pair, with the end factor computed on the
first r+1 sites. -/
theorem EndTerm.average (h : EndTerm (w+1) X B) (hr : w ≤ r) (hn : r ≤ n)
    (A : Joint α d (n+1)) :
    ‖gibbs (free η α n + X) β A - ntr (siteHom α _ (Renewal.free η β Θ (n+1) 0 (n+1)) *
        (endFactor η β X r * A)) / totalWeight Θ X‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*(endPrice η (-β) w B * (1/2)^(r-w)) / ‖totalWeight Θ X‖ *
        ‖A‖ := by
  rw [gibbs_state (Θ:=Θ) h.herm,← sub_div,norm_div,div_mul_eq_mul_div,← ntr_sub,← Matrix.mul_sub,
    ← Matrix.sub_mul]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hw := free_weighted (n:=n+1) (a:=0) (k:=n+1) η β Θ (by omega)
  rw [Nat.zero_add] at hw
  have hc := (law η β Θ).upper (n+1)
  have h₀ := (law η β Θ).upos (n+1)
  refine (hw.joint _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hc ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (h.factor_tail hr hn) (norm_nonneg _))) (norm_nonneg _) (h₀.le.trans hc)

end State

end Kpz.ThermalTransport.FiniteRow
