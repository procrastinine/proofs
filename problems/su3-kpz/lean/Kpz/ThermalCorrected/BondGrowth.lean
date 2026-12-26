import Kpz.ThermalRegister.CutLocalRatios
import Kpz.ThermalRegister.CutBall
import Kpz.ThermalCorrected.SiteMean

/-!
# Relative Gibbs weights near a set of sites

Two energies of a chain that differ only near a given set of sites have
relative weights which are local around this set. To prove this, one adds the
bonds of the chain in layers that grow outwards from the set. The error of
the approximation is smaller than every exponential in the number of layers,
also after an evolution in imaginary time. The set may consist of several
parts, for example a cut and one end of the chain.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalState.Amplification
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected

variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [NeZero d]

/-- An operator on a set of sites commutes with a physical operator away from it. -/
theorem OnSites.commute_physical {A : Finset (Fin n)} {X : Joint α d n} (hX : OnSites A X) {Z : Obs d n}
    (hZ : ∀ j ∈ A, (siteMU j).Comm Z) : Commute X (siteHom α _ Z) := by
  obtain ⟨B,hB⟩ := hX.split
  apply (splitHom A α d).injective
  rw [map_mul,map_mul,hB,split_outer A hZ,auxHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

/-- Sets of bonds that grow by a bounded number of bonds and contain all neighbours of the preceding set. -/
structure Growth (U : ℕ → Finset (Fin n)) (A : Finset (Fin (n+1))) (M : ℕ) : Prop where
  near : ∀ j, ∀ b ∈ U j, ∀ b' : Fin n, b'.val ≤ b.val+1 → b.val ≤ b'.val+1 → b' ∈ U (j+1)
  touch : ∀ b : Fin n, b.castSucc ∈ A ∨ b.succ ∈ A → b ∈ U 1
  card : ∀ j, (U (j+1) \ U j).card ≤ M
  full : ∃ N, U N = univ

/-- The sites of a set of bonds. -/
def touched (T : Finset (Fin n)) : Finset (Fin (n+1)) := T.image Fin.castSucc ∪ T.image Fin.succ

theorem mem_touched {T : Finset (Fin n)} {i : Fin (n+1)} :
    i ∈ touched T ↔ ∃ b ∈ T, i.val = b.val ∨ i.val = b.val+1 := by
  simp only [touched,mem_union,mem_image]
  constructor
  · rintro (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
    · exact ⟨b,hb,.inl rfl⟩
    · exact ⟨b,hb,.inr rfl⟩
  · rintro ⟨b,hb,h|h⟩
    · exact .inl ⟨b,hb,Fin.ext h.symm⟩
    · exact .inr ⟨b,hb,Fin.ext h.symm⟩

namespace Growth
variable {U U' : ℕ → Finset (Fin n)} {A A' : Finset (Fin (n+1))} {M M' : ℕ}

theorem step (h : Growth U A M) (j : ℕ) : U j ⊆ U (j+1) :=
  fun b hb => h.near j b hb b (Nat.le_succ _) (Nat.le_succ _)

theorem mono (h : Growth U A M) {j k : ℕ} (hj : j ≤ k) : U j ⊆ U k :=
  monotone_nat_of_le_succ h.step hj

theorem far (h : Growth U A M) (j : ℕ) {b b' : Fin n} (hb : b ∈ U j) (hb' : b' ∉ U (j+1)) :
    b.val+1 < b'.val ∨ b'.val+1 < b.val := by
  by_contra hh
  push Not at hh
  exact hb' (h.near j b hb b' hh.1 hh.2)

theorem apart (h : Growth U A M) (j : ℕ) {b : Fin n} (hb : b ∉ U (j+1)) : b.castSucc ∉ A ∧ b.succ ∉ A := by
  have h₁ : b ∉ U 1 := fun hh => hb (h.mono (by omega) hh)
  exact ⟨fun hh => h₁ (h.touch b (.inl hh)),fun hh => h₁ (h.touch b (.inr hh))⟩

theorem size (h : Growth U A M) (j : ℕ) : (U j).card ≤ (U 0).card+j*M := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h₁ := Finset.card_sdiff_add_card_eq_card (h.step j)
    have h₂ := h.card j
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem union (h : Growth U A M) (h' : Growth U' A' M') :
    Growth (fun j => U j ∪ U' j) (A ∪ A') (M+M') where
  near j b hb b' h₁ h₂ := by
    rcases mem_union.mp hb with hb | hb
    · exact mem_union_left _ (h.near j b hb b' h₁ h₂)
    · exact mem_union_right _ (h'.near j b hb b' h₁ h₂)
  touch b hb := by
    simp only [mem_union] at hb
    rcases hb with (hb|hb)|(hb|hb)
    · exact mem_union_left _ (h.touch b (.inl hb))
    · exact mem_union_right _ (h'.touch b (.inl hb))
    · exact mem_union_left _ (h.touch b (.inr hb))
    · exact mem_union_right _ (h'.touch b (.inr hb))
  card j := by
    refine (card_le_card (t:=(U (j+1) \ U j) ∪ (U' (j+1) \ U' j)) ?_).trans
      ((card_union_le _ _).trans (add_le_add (h.card j) (h'.card j)))
    intro b hb
    simp only [mem_sdiff,mem_union] at hb ⊢
    tauto
  full := by
    obtain ⟨N,hN⟩ := h.full
    exact ⟨N,by rw [hN]; exact union_eq_left.mpr (subset_univ _)⟩

/-- The sites reached after some layers. -/
def region (U : ℕ → Finset (Fin n)) (A : Finset (Fin (n+1))) (k : ℕ) : Finset (Fin (n+1)) := A ∪ touched (U k)

theorem region_mono (h : Growth U A M) {j k : ℕ} (hj : j ≤ k) : region U A j ⊆ region U A k := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ hi
  · obtain ⟨b,hb,hh⟩ := mem_touched.mp hi
    exact mem_union_right _ (mem_touched.mpr ⟨b,h.mono hj hb,hh⟩)

theorem shift (h : Growth U A M) (k : ℕ) : Growth (fun j => U (k+j)) (region U A k) M where
  near j b hb b' h₁ h₂ := h.near (k+j) b hb b' h₁ h₂
  touch b hb := by
    have h₁ (i : Fin (n+1)) (hi : i ∈ touched (U k)) (h₂ : i.val = b.val ∨ i.val = b.val+1) : b ∈ U (k+1) := by
      obtain ⟨b',hb',h₃⟩ := mem_touched.mp hi
      exact h.near k b' hb' b (by omega) (by omega)
    rcases hb with hb | hb
    · rcases mem_union.mp hb with hb | hb
      · exact h.mono (by omega) (h.touch b (.inl hb))
      · exact h₁ _ hb (.inl rfl)
    · rcases mem_union.mp hb with hb | hb
      · exact h.mono (by omega) (h.touch b (.inr hb))
      · exact h₁ _ hb (.inr rfl)
  card j := h.card (k+j)
  full := by
    obtain ⟨N,hN⟩ := h.full
    exact ⟨N,eq_univ_of_forall fun b => h.mono (by omega) (hN ▸ mem_univ b)⟩

end Growth

theorem ball_growth (x : Fin (n+1)) (r : ℕ) :
    Growth (fun j => ballBonds x (r+j)) (univ.filter fun i => (offset x i).natAbs ≤ r) 2 where
  near j b hb b' h₁ h₂ := by
    rw [mem_ballBonds] at hb ⊢
    omega
  touch b hb := by
    rw [mem_filter,mem_filter] at hb
    simp only [mem_univ,true_and,offset,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at hb
    rw [mem_ballBonds]
    omega
  card j := shell_size x (r+j)
  full := ⟨n,eq_univ_of_forall fun b => by rw [mem_ballBonds]; omega⟩

/-- The energy of a set of bonds is supported on their sites. -/
theorem bonds_sites (η : Bond d) {T : Finset (Fin n)} {A : Finset (Fin (n+1))}
    (h : ∀ b ∈ T, b.castSucc ∈ A ∧ b.succ ∈ A) : OnSites A (siteHom α _ (bondEnergy η T)) := by
  intro j hj a b
  rw [SU_E,← map_mul,← map_mul]
  refine congrArg _ (bondEnergy_nonlocal η T (fun k hk => ⟨fun he => hj ?_,fun he => hj ?_⟩) a b)
  · rw [show j = k.castSucc from Fin.ext he]
    exact (h k hk).1
  · rw [show j = k.succ from Fin.ext he]
    exact (h k hk).2

/-- An operator on a set of sites commutes with the energy of the bonds away from it. -/
theorem bonds_commute (η : Bond d) {T : Finset (Fin n)} {A : Finset (Fin (n+1))} {X : Joint α d (n+1)}
    (hX : OnSites A X) (h : ∀ b ∈ T, b.castSucc ∉ A ∧ b.succ ∉ A) : Commute X (siteHom α _ (bondEnergy η T)) := by
  refine hX.commute_physical fun j hj => bondEnergy_nonlocal η T fun k hk => ⟨fun he => (h k hk).1 ?_,fun he => (h k hk).2 ?_⟩
  · rwa [← show j = k.castSucc from Fin.ext he]
  · rwa [← show j = k.succ from Fin.ext he]

namespace Growth
variable {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))} {M : ℕ} (h : Growth U A M) (η : Bond d) (S : Finset (Fin n))
  (t : ℝ) {X Y : Joint α d (n+1)}
include h

theorem energy_step (j : ℕ) : bondEnergy η (S ∩ U j)-bondEnergy η (S ∩ U (j+1)) = -bondEnergy η (S ∩ (U (j+1) \ U j)) := by
  have h₁ : S ∩ U j ⊆ S ∩ U (j+1) := inter_subset_inter_left (h.step j)
  have h₂ : (S ∩ U (j+1)) \ (S ∩ U j) = S ∩ (U (j+1) \ U j) := by
    ext b
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← neg_sub,bondEnergy,bondEnergy,← Finset.sum_sdiff_eq_sub h₁,h₂,bondEnergy]

theorem energy_step_norm (j : ℕ) : ‖bondEnergy η (S ∩ U j)-bondEnergy η (S ∩ U (j+1))‖ ≤ M*‖η.h‖ := by
  rw [h.energy_step,norm_neg]
  refine (bondEnergy_norm η _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact_mod_cast (card_le_card inter_subset_right).trans (h.card j)

theorem energy_size (j : ℕ) : ‖bondEnergy η (S ∩ U j)‖ ≤ ((U 0).card+j*M)*‖η.h‖ := by
  refine (bondEnergy_norm η _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact_mod_cast (card_le_card inter_subset_right).trans (h.size j)

theorem energy_inner (j : ℕ) (hX : OnSites A X) : Commute (siteHom α _ (bondEnergy η (S ∩ U j))+X)
    (siteHom α _ (bondEnergy η (S ∩ U (j+1))-bondEnergy η (S ∩ U (j+2)))) := by
  rw [h.energy_step η S (j+1),map_neg]
  refine Commute.neg_right (Commute.add_left ?_ ?_)
  · refine bonds_commute (A:=touched (U j)) η (bonds_sites η fun b hb =>
      ⟨mem_touched.mpr ⟨b,(mem_inter.mp hb).2,.inl rfl⟩,mem_touched.mpr ⟨b,(mem_inter.mp hb).2,.inr rfl⟩⟩) fun b hb => ?_
    have h₁ := (mem_sdiff.mp (mem_inter.mp hb).2).2
    constructor
    · intro hh
      obtain ⟨b',hb',he⟩ := mem_touched.mp hh
      have := h.far j hb' h₁
      simp only [Fin.val_castSucc] at he
      omega
    · intro hh
      obtain ⟨b',hb',he⟩ := mem_touched.mp hh
      have := h.far j hb' h₁
      simp only [Fin.val_succ] at he
      omega
  · exact bonds_commute η hX fun b hb => h.apart j (mem_sdiff.mp (mem_inter.mp hb).2).2

theorem layers (hX : OnSites A X) : Layers (fun j => t•siteHom α _ (bondEnergy η (S ∩ U j))) X (2*(|t| * (M*‖η.h‖))) where
  step j := by
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs]
    gcongr
    exact (norm_siteHom _ _).trans (h.energy_step_norm η S j)
  outer j := by
    rw [← smul_sub,← map_sub]
    refine Commute.smul_left ?_ t
    have h₁ := h.energy_inner η S j hX
    have h₂ := h.energy_inner η S j (OnSites.zero (α:=α) (d:=d) (S:=A))
    have h₃ := h₁.sub_left h₂
    simpa using h₃.symm
  inner j := by
    rw [← smul_sub,← map_sub]
    have h₂ := h.energy_inner η S j (OnSites.zero (α:=α) (d:=d) (S:=A))
    rw [add_zero] at h₂
    exact (h₂.smul_left t).smul_right t

/-- The evolution of an operator on the initial set. -/
theorem imaginary_norm [Nonempty α] (hX : OnSites A X) {r : ℕ} (hr : (U 0).card ≤ r) :
    ‖imaginary (siteHom α _ (bondEnergy η S)) t X‖ ≤ 2*(‖X‖*(Real.exp (2*|t| * ‖η.h‖*r)*
      Real.exp (2*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖)))))) := by
  obtain ⟨N,hN⟩ := h.full
  have hs := (h.layers η S t hX).bounded N
  have hz : ‖t•siteHom α (Cfg d (n+1)) (bondEnergy η (S ∩ U 0))‖ ≤ |t| * (r*‖η.h‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans ((h.energy_size η S 0).trans ?_)) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact_mod_cast hr
  rw [hN,inter_univ,imaginary_scale] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by norm_num))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr (add_le_add ?_ le_rfl)
  linarith

end Growth

/-- The energy of the bonds in the given layers together with an operator. -/
def layerEnergy (η : Bond d) (S : Finset (Fin n)) (U : ℕ → Finset (Fin n)) (X : Joint α d (n+1)) (j : ℕ) : Joint α d (n+1) :=
  siteHom α _ (bondEnergy η (S ∩ U j))+X

/-- The relative weight of two energies on the given layers. -/
def layerRatio (η : Bond d) (S : Finset (Fin n)) (U : ℕ → Finset (Fin n)) (t : ℝ) (X Y : Joint α d (n+1)) (j : ℕ) :
    Joint α d (n+1) := ThermalState.weight (layerEnergy η S U X j) t*ThermalState.weight (layerEnergy η S U Y j) (-t)

/-- The relative weight of two energies on the whole chain. -/
def energyRatio (η : Bond d) (S : Finset (Fin n)) (t : ℝ) (X Y : Joint α d (n+1)) : Joint α d (n+1) :=
  ThermalState.weight (siteHom α _ (bondEnergy η S)+X) t*ThermalState.weight (siteHom α _ (bondEnergy η S)+Y) (-t)

namespace Growth
variable {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))} {M : ℕ} (h : Growth U A M) (η : Bond d) (S : Finset (Fin n))
  (t : ℝ) {X Y : Joint α d (n+1)}

def pairEnergy (η : Bond d) (S : Finset (Fin n)) (U : ℕ → Finset (Fin n)) (t : ℝ) (X Y : Joint α d (n+1)) (j : ℕ) (b : Bool) :
    Joint α d (n+1) := (-t)•layerEnergy η S U (if b then Y else X) j

theorem pairEnergy_corner (j : ℕ) : imaginary (direct (pairEnergy η S U t X Y j)) 1 (corner (1 : Joint α d (n+1))) =
    corner (layerRatio η S U t X Y j) := by
  rw [imaginary_corner,Matrix.mul_one]
  simp only [pairEnergy,Bool.false_eq_true,ite_false,ite_true,layerRatio,ThermalState.weight,← smul_neg,neg_smul,one_smul,neg_neg]

include h

theorem pair_layers (hX : OnSites A X) (hY : OnSites A Y) :
    Layers (fun j => direct (pairEnergy η S U t X Y j)) (corner (1 : Joint α d (n+1))) (2*(|t| * (M*‖η.h‖))) where
  step j := by
    rw [← map_sub]
    refine mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) fun b => ?_) (by norm_num)
    rw [Pi.sub_apply,pairEnergy,pairEnergy,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,layerEnergy,layerEnergy,
      add_sub_add_right_eq_sub,← map_sub]
    exact mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans (h.energy_step_norm η S j)) (abs_nonneg _)
  outer j := by
    rw [← map_sub]
    unfold Commute SemiconjBy
    rw [direct_corner,corner_direct,Matrix.mul_one,Matrix.one_mul]
    simp only [Pi.sub_apply,pairEnergy,← smul_sub,layerEnergy,add_sub_add_right_eq_sub]
  inner j := by
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    have hZ : OnSites A (if b then Y else X) := by
      cases b
      · exact hX
      · exact hY
    simp only [Pi.mul_apply,Pi.sub_apply,pairEnergy,← smul_sub,layerEnergy,add_sub_add_right_eq_sub,← map_sub]
    exact (((h.energy_inner η S j hZ).smul_left (-t)).smul_right (-t)).eq

omit h in
theorem _root_.Kpz.ThermalCorrected.layerRatio_sites (hX : OnSites A X) (hY : OnSites A Y) (j : ℕ) :
    OnSites (region U A j) (layerRatio η S U t X Y j) := by
  have hE (Z : Joint α d (n+1)) (hZ : OnSites A Z) : OnSites (region U A j) (layerEnergy η S U Z j) :=
    (bonds_sites η fun b hb => ⟨mem_union_right _ (mem_touched.mpr ⟨b,(mem_inter.mp hb).2,.inl rfl⟩),
      mem_union_right _ (mem_touched.mpr ⟨b,(mem_inter.mp hb).2,.inr rfl⟩)⟩).add (hZ.mono subset_union_left)
  have hw (Z : Joint α d (n+1)) (hZ : OnSites A Z) (s : ℝ) :
      OnSites (region U A j) (ThermalState.weight (layerEnergy η S U Z j) s) := fun i hi a b =>
    (commute_weight _ _ (hE Z hZ i hi a b)).eq
  exact (hw X hX t).mul (hw Y hY (-t))

theorem ratio_step [Nonempty α] {B q : ℝ} {r : ℕ} (hr : (U 0).card ≤ r) (hX : OnSites A X) (hY : OnSites A Y)
    (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) (hq : 0 < q) (k : ℕ) :
    ‖layerRatio η S U t X Y (k+1)-layerRatio η S U t X Y k‖ ≤
      Real.exp (2*(|t| * (r*‖η.h‖+B))+q*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖))))*(1/q)^(k+1) := by
  have hu := (h.pair_layers η S t hX hY).scaled_layer hq (k+1)
  rw [previous,pairEnergy_corner,pairEnergy_corner,corner_sub,corner_norm,corner_norm,norm_one,one_mul] at hu
  have hb : 0 ≤ B := (norm_nonneg _).trans hx
  have hc : ‖direct (pairEnergy η S U t X Y 0)‖ ≤ |t| * (r*‖η.h‖+B) := by
    refine direct_norm _ (by positivity) (fun b => ?_)
    rw [pairEnergy,norm_smul,Real.norm_eq_abs,abs_neg,layerEnergy]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_siteHom _ _).trans
      ((h.energy_size η S 0).trans ?_)) ?_)) (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact_mod_cast hr
    · cases b
      · exact hx
      · exact hy
  refine hu.trans ?_
  gcongr

theorem ratio_base [Nonempty α] {B : ℝ} {r : ℕ} (hr : (U 0).card ≤ r) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) :
    ‖layerRatio η S U t X Y 0‖ ≤ Real.exp (2*(|t| * (r*‖η.h‖+B))) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans hx
  have hw (Z : Joint α d (n+1)) (hZ : ‖Z‖ ≤ B) (s : ℝ) (hs : |s| = |t|) :
      ‖ThermalState.weight (layerEnergy η S U Z 0) s‖ ≤ Real.exp (|t| * (r*‖η.h‖+B)) := by
    refine (Kpz.Experiment.norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul,Real.norm_eq_abs,hs,norm_neg,layerEnergy]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_siteHom _ _).trans
      ((h.energy_size η S 0).trans ?_)) hZ)) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact_mod_cast hr
  rw [layerRatio,two_mul,Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (hw X hx t rfl) (hw Y hy (-t) (abs_neg t)) (norm_nonneg _) (Real.exp_pos _).le)

end Growth

/-- The relative weight of two energies that differ near a set of sites has local approximations with an arbitrary
exponential rate, also after an evolution in imaginary time with any subset of the bonds. The constant is uniform for bounded imaginary times. -/
theorem ratio_uniform (η : Bond d) (t B : ℝ) (r M : ℕ) {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ (X Y : Joint α d (n+1)), OnSites A X → OnSites A Y → ‖X‖ ≤ B → ‖Y‖ ≤ B →
        ∀ (S S' : Finset (Fin n)) (t' s : ℝ), |t'| ≤ |t| → |s| ≤ |t| → ∀ k : ℕ,
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t' X Y k)‖ ≤ C ∧
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (energyRatio η S t' X Y-layerRatio η S U t' X Y k)‖ ≤ C*(1/q)^k := by
  let E := Real.exp (2*|t| * ‖η.h‖*M)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  let L := Real.exp (2*|t| * ‖η.h‖*r)*Real.exp (2*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖))))
  have hL : 0 < L := by positivity
  let P := Real.exp (2*(|t| * (r*‖η.h‖+B))+q*E*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖))))
  have hP : 0 < P := Real.exp_pos _
  let D := 2*(P*L)
  have hD : 0 < D := by positivity
  let D₀ := 2*(Real.exp (2*(|t| * (r*‖η.h‖+B)))*L)
  have hD₀ : 0 < D₀ := by positivity
  let g := (1-1/q)⁻¹
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hq₁ : 1/q < 1 := (div_lt_one hq₀).mpr hq
  have hg : 1 ≤ g := (one_le_inv₀ (by linarith)).mpr (by linarith [one_div_pos.mpr hq₀])
  refine ⟨D₀+D*g,by positivity,fun {n α} _ _ _ {U A} h hr X Y hX hY hx hy S S' t' s ht hs k => ?_⟩
  let G := layerRatio η S U t' X Y
  have hadd (Z Z' : Joint α d (n+1)) : imaginary (siteHom α _ (bondEnergy η S')) s (Z+Z') =
      imaginary (siteHom α _ (bondEnergy η S')) s Z+imaginary (siteHom α _ (bondEnergy η S')) s Z' := by
    simp only [imaginary,Matrix.mul_add,Matrix.add_mul]
  have hloc (m : ℕ) {Z : Joint α d (n+1)} (hZ : OnSites (Growth.region U A m) Z) :
      ‖imaginary (siteHom α _ (bondEnergy η S')) s Z‖ ≤ 2*(‖Z‖*(E^m*L)) := by
    have h₁ : (U (m+0)).card ≤ r+m*M := (h.size m).trans (Nat.add_le_add_right hr _)
    refine ((h.shift m).imaginary_norm η S' s hZ h₁).trans ?_
    have h₂ : Real.exp (2*|s| * ‖η.h‖*((r+m*M:ℕ):ℝ))*Real.exp (2*(2*(|s| * (M*‖η.h‖)))*Real.exp (2*(|s| * (M*‖η.h‖)))) ≤ E^m*L := by
      have h₃ : E^m*L = Real.exp (2*|t| * ‖η.h‖*((r+m*M:ℕ):ℝ))*
          Real.exp (2*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖)))) := by
        simp only [E,L]
        rw [← Real.exp_nat_mul,← mul_assoc,← Real.exp_add]
        push_cast
        ring_nf
      rw [h₃]
      gcongr
    gcongr
  have hstep (j : ℕ) : ‖imaginary (siteHom α _ (bondEnergy η S')) s (G (j+1)-G j)‖ ≤ D*(1/q)^(j+1) := by
    have h₂ : ‖G (j+1)-G j‖ ≤ P*(1/(q*E))^(j+1) := by
      refine (h.ratio_step η S t' hr hX hY hx hy (mul_pos hq₀ (zero_lt_one.trans_le hE)) j).trans ?_
      have hB : 0 ≤ B := (norm_nonneg _).trans hx
      simp only [P]
      gcongr
    have h₃ : OnSites (Growth.region U A (j+1)) (G (j+1)-G j) := (layerRatio_sites η S t' hX hY _).sub
      ((layerRatio_sites η S t' hX hY _).mono (h.region_mono (Nat.le_succ _)))
    refine (hloc (j+1) h₃).trans ?_
    have hE' : E ≠ 0 := (zero_lt_one.trans_le hE).ne'
    calc 2*(‖_‖*(E^(j+1)*L)) ≤ 2*(P*(1/(q*E))^(j+1)*(E^(j+1)*L)) := by gcongr
      _ = 2*(P*((1/(q*E))^(j+1)*E^(j+1))*L) := by ring
      _ = D*(1/q)^(j+1) := by
          rw [← mul_pow,show 1/(q*E)*E = 1/q by field_simp]
          simp only [D]
          ring
  have htel (j m : ℕ) : ‖imaginary (siteHom α _ (bondEnergy η S')) s (G (j+m)-G j)‖ ≤ D*g*(1/q)^j := by
    have h₁ : ‖imaginary (siteHom α _ (bondEnergy η S')) s (G (j+m)-G j)‖ ≤ ∑ i ∈ range m, D*(1/q)^(j+i+1) := by
      induction m with
      | zero => simp [imaginary]
      | succ m ih =>
        rw [Finset.sum_range_succ,show G (j+(m+1))-G j = (G (j+m)-G j)+(G (j+m+1)-G (j+m)) by abel_nf,hadd]
        exact (norm_add_le _ _).trans (add_le_add ih (hstep (j+m)))
    refine h₁.trans ?_
    have h₃ : ∑ i ∈ range m, D*(1/q)^(j+i+1) = D*(1/q)^(j+1)*∑ i ∈ range m, (1/q)^i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h₄ : ∑ i ∈ range m, (1/q)^i ≤ g := by
      have h₅ := (summable_geometric_of_lt_one (by positivity) hq₁).sum_le_tsum (range m) (fun i _ => by positivity)
      rwa [tsum_geometric_of_lt_one (by positivity) hq₁] at h₅
    rw [h₃]
    have h₆ : D*(1/q)^(j+1) ≤ D*(1/q)^j := by
      rw [pow_succ]
      have : 0 ≤ D*(1/q)^j := by positivity
      nlinarith
    calc _ ≤ D*(1/q)^j*g := by gcongr
      _ = _ := by ring
  have hbase : ‖imaginary (siteHom α _ (bondEnergy η S')) s (G 0)‖ ≤ D₀ := by
    refine (hloc 0 (layerRatio_sites η S t' hX hY 0)).trans ?_
    have hB : 0 ≤ B := (norm_nonneg _).trans hx
    have : ‖G 0‖ ≤ Real.exp (2*(|t| * (r*‖η.h‖+B))) := (h.ratio_base η S t' hr hx hy).trans (by gcongr)
    rw [pow_zero,one_mul]
    simp only [D₀]
    gcongr
  obtain ⟨N,hN⟩ := h.full
  have hfull : energyRatio η S t' X Y = G (k+N) := by
    have hu : U (k+N) = univ := eq_univ_of_forall fun b => h.mono (by omega) (hN ▸ mem_univ b)
    simp only [G,energyRatio,layerRatio,layerEnergy,hu,inter_univ]
  constructor
  · have h₂ : G k = (G (0+k)-G 0)+G 0 := by rw [zero_add,sub_add_cancel]
    change ‖imaginary _ s (G k)‖ ≤ _
    rw [h₂,hadd]
    refine (norm_add_le _ _).trans ((add_le_add (htel 0 k) hbase).trans ?_)
    rw [pow_zero,mul_one,add_comm]
  · rw [hfull]
    refine (htel k N).trans ?_
    have : 0 ≤ (1/q)^k := by positivity
    nlinarith

/-- The relative weight of two energies that differ near a set of sites has local approximations with an arbitrary exponential rate. -/
theorem ratio_local (η : Bond d) (t B : ℝ) (r M : ℕ) {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ (X Y : Joint α d (n+1)), OnSites A X → OnSites A Y → ‖X‖ ≤ B → ‖Y‖ ≤ B →
        ∀ (S S' : Finset (Fin n)) (s : ℝ), |s| ≤ |t| → ∀ k : ℕ,
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X Y k)‖ ≤ C ∧
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (energyRatio η S t X Y-layerRatio η S U t X Y k)‖ ≤ C*(1/q)^k := by
  obtain ⟨C,hC,h⟩ := ratio_uniform η t B r M hq
  exact ⟨C,hC,fun hg hr X Y hX hY hx hy S S' s hs k => h hg hr X Y hX hY hx hy S S' t s le_rfl hs k⟩

end Kpz.ThermalCorrected
