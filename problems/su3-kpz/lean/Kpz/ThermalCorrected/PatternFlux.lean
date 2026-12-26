import Kpz.ThermalCorrected.CurrentOverlap

/-!
# The commutator of a corrected charge with the energy

If the complete terms on the first and on the last site are added to the energy of the bonds, then the commutator of the corrected charge with the energy consists of two spins at
the ends. The commutators with the two added terms act on a bounded number of sites, because the terms commute with the spins of their sites. Without the added terms the commutator
is therefore the difference of an operator on the first sites and an operator on the last sites. At infinite temperature the added terms do not change the average of the product of
the first operator with the total spin.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Cartesian SpinMoment Filter
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m n r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {γ : Type} [Fintype γ] [DecidableEq γ] {κ : ℝ} {q : One d}

namespace Pattern
variable (R : Pattern S γ)

/-- The corrected charge commutes with the total spin in the same direction. -/
lemma charge_total_spin (n : ℕ) : Commute (R.charge (n+1)) (∑ i : Fin (n+1), loc i (S 2)) := by
  have h := ((R.family (n+1)).corrected_vector (R.inside (n+1)) (Nat.zero_le (n+1))).zz
  have hs : Q (R.family (n+1)).S 0 (n+1) 2 = ∑ i : Fin (n+1), loc i (S 2) := by
    change Q (spinAt S (n+1)) 0 (n+1) 2 = _
    rw [sum_spin,whole_spin]
    rfl
  rw [hs] at h
  exact (sub_eq_zero.mp h).symm

/-- The translates in a chain that contain a given site. -/
def around (n x : ℕ) : Finset (γ × ℕ) := (R.inside n).filter fun i => i.2 ≤ x ∧ x < i.2+R.width i.1

lemma derivation_zero {X Y : Obs d n} (h : Commute X Y) : spinDeriv X Y = 0 := by rw [spinDeriv,h.eq,sub_self,smul_zero]

/-- An operator that commutes with the spins of its site sees only the corrections that contain this site. -/
lemma site_charge (hq : ∀ i, Commute q (S i)) (x : Fin (n+1)) :
    spinDeriv (loc x q) (R.charge (n+1)) = ∑ i ∈ R.around (n+1) x.val, spinDeriv (loc x q) (R.place (n+1) i 2) := by
  have hs (y : ℕ) (a : Fin 3) : Commute (loc x q) (spinAt S (n+1) y a) := by
    rw [spinAt]
    split
    · rename_i hy
      by_cases h : x = ⟨y,hy⟩
      · subst h
        change loc _ _*loc _ _ = loc _ _*loc _ _
        rw [loc_mul_loc,loc_mul_loc,(hq a).eq]
      · exact loc_comm h _ _
    · exact Commute.zero_right _
  have hp : Commute (loc x q) (pairs (spinAt S (n+1)) 0 (n+1) 2) := by
    rw [pairs,Finset.sum_apply]
    refine Commute.sum_right _ _ _ fun y _ => ?_
    rw [Finset.sum_apply]
    exact Commute.sum_right _ _ _ fun z _ => ((hs z 0).mul_right (hs y 1)).sub_right ((hs z 1).mul_right (hs y 0))
  have hc : R.charge (n+1) = pairs (spinAt S (n+1)) 0 (n+1) 2 + ∑ i ∈ R.inside (n+1), R.place (n+1) i 2 := by
    rw [Pattern.charge,Family.corrected,Family.Z,Pi.add_apply,Finset.sum_apply]
    have ha : (R.family (n+1)).active (R.inside (n+1)) 0 (n+1) = R.inside (n+1) :=
      Finset.filter_eq_self.mpr fun i hi => ⟨Nat.zero_le _,R.mem_inside.mp hi⟩
    rw [ha]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,one_smul]; rfl)
  have hd (X Y : Obs d (n+1)) : spinDeriv (loc x q) (X+Y) = spinDeriv (loc x q) X+spinDeriv (loc x q) Y := by
    simp only [spinDeriv,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,smul_add]
  have hsum (s : Finset (γ × ℕ)) (g : γ × ℕ → Obs d (n+1)) : spinDeriv (loc x q) (∑ i ∈ s, g i) = ∑ i ∈ s, spinDeriv (loc x q) (g i) := by
    simp only [spinDeriv,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.smul_sum]
  rw [hc,hd,derivation_zero hp,zero_add,hsum,around,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split
  · rfl
  · rename_i h
    have hi' := R.mem_inside.mp hi
    rw [R.place_fits i hi']
    have h₁ := pad_avoid hi' (R.term i.1 2) x.val (by omega) q
    rw [dite_eq_left x.isLt] at h₁
    exact derivation_zero h₁.symm

lemma site_place_before (x : Fin (n+1)) {i : γ × ℕ} {p : ℕ} (hi : i.2+R.width i.1 ≤ n+1) (h : i.2+R.width i.1 ≤ p) (hx : x.val < p) : Before p (spinDeriv (loc x q) (R.place (n+1) i 2)) := by
  have h₁ : Before p (loc x q) := (loc_before x q).weaken hx
  have h₂ : Before p (R.place (n+1) i 2) := by
    rw [R.place_fits i hi]
    exact fun j hj => pad_site_outside j (.inr (h.trans hj)) _
  exact ((h₁.mul h₂).sub (h₂.mul h₁)).smul _

lemma site_place_after (x : Fin (n+1)) {i : γ × ℕ} {p : ℕ} (hi : i.2+R.width i.1 ≤ n+1) (h : p ≤ i.2) (hx : p ≤ x.val) : After p (spinDeriv (loc x q) (R.place (n+1) i 2)) := by
  have h₁ : After p (loc x q) := (loc_after x q).weaken hx
  have h₂ : After p (R.place (n+1) i 2) := by
    rw [R.place_fits i hi]
    exact fun j hj => pad_site_outside j (.inl (lt_of_lt_of_le hj h)) _
  exact ((h₁.mul h₂).sub (h₂.mul h₁)).smul _

lemma site_place_norm (x : Fin (n+1)) {i : γ × ℕ} (hi : i.2+R.width i.1 ≤ n+1) : ‖spinDeriv (loc x q) (R.place (n+1) i 2)‖ ≤ 2*‖q‖*‖R.term i.1 2‖ := by
  have h (X Y : Obs d (n+1)) : ‖spinDeriv X Y‖ ≤ 2*‖X‖*‖Y‖ := by
    rw [spinDeriv,norm_smul,Complex.norm_I,one_mul]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
    ring
  refine (h _ _).trans ?_
  rw [R.place_fits i hi]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Experiment.norm_loc_op_le _ _) zero_le_two) (Experiment.norm_padL_le (by omega) 0 _) (norm_nonneg _) (by positivity)

variable (f : Completion S) (κ)

/-- The part of the commutator with the energy of the bonds at the first sites. -/
def firstFlux (n : ℕ) : Obs d (n+1) := (κ:ℂ) • loc 0 (S 2) - spinDeriv (loc 0 f.first) (R.charge (n+1))

/-- The part of the commutator with the energy of the bonds at the last sites. -/
def lastFlux (n : ℕ) : Obs d (n+1) := (κ:ℂ) • loc (Fin.last n) (S 2) + spinDeriv (loc (Fin.last n) f.last) (R.charge (n+1))

variable (hw : ∀ c, R.width c ≤ r)
include hw

lemma firstFlux_term (hη : Isotropic η S) : FirstTerm (R.firstFlux κ f) (S 2) r where
  before n hn := by
    have h₀ : Before (r+1) (loc (0 : Fin (n+1)) (S 2)) := (loc_before 0 _).weaken (by simp)
    refine (h₀.smul _).sub ?_
    rw [R.site_charge f.first_spin]
    refine Avoid.sum _ _ fun i hi => ?_
    obtain ⟨h₁,h₂,-⟩ := Finset.mem_filter.mp hi
    have h₃ := hw i.1
    exact R.site_place_before _ (R.mem_inside.mp h₁) (by simp only [Fin.val_zero] at h₂; omega) (by simp)
  grow n hn := by
    have hp : 0+(n+1) ≤ n+2 := by omega
    have hl (o : One d) : padL d 0 (n+2) 0 (n+1) (loc (0 : Fin (n+1)) o) = loc (0 : Fin (n+2)) o := padL_loc hp 0 0 0 (by simp) o
    have hs : R.around (n+1) 0 = R.around (n+2) 0 := by
      ext i
      have h₃ := hw i.1
      simp only [around,Finset.mem_filter,R.mem_inside]
      omega
    rw [firstFlux,firstFlux,R.site_charge f.first_spin,R.site_charge f.first_spin,map_sub,map_smul,hl,map_sum]
    simp only [Fin.val_zero]
    rw [hs]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h₁ : i.2+R.width i.1 ≤ n+1 := by
      rw [← hs] at hi
      exact R.mem_inside.mp (Finset.mem_filter.mp hi).1
    have h₂ : padL d 0 (n+2) 0 (n+1) (R.place (n+1) i 2) = R.place (n+2) i 2 := by
      rw [R.place_shift hp i h₁]
      exact congrArg (fun j => R.place (n+2) j 2) (Prod.ext rfl (Nat.zero_add _))
    rw [spinDeriv,map_smul,map_sub,padL_mul hp,padL_mul hp,hl,h₂]
  herm n hn := by
    rw [firstFlux,conjTranspose_sub,conjTranspose_smul,conjTranspose_loc,hη.herm 2,Complex.star_def,Complex.conj_ofReal,spinDeriv,conjTranspose_smul,conjTranspose_sub,
      conjTranspose_mul,conjTranspose_mul,charge_star,conjTranspose_loc,f.first_herm,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  spin n hn := by
    have h₁ : Commute (loc (0 : Fin (n+1)) (S 2)) (∑ i : Fin (n+1), loc i (S 2)) := site_total (Commute.refl _) 0
    have h₂ : Commute (loc (0 : Fin (n+1)) f.first) (∑ i : Fin (n+1), loc i (S 2)) := site_total (f.first_spin 2) 0
    have h₃ := R.charge_total_spin n
    exact (h₁.smul_left _).sub_left (((h₂.mul_left h₃).sub_left (h₃.mul_left h₂)).smul_left _)

lemma lastFlux_sites : LastSites (R.lastFlux κ f) r (‖S 2‖*|κ|+2*‖f.last‖*∑ c, ‖R.term c 2‖) where
  after n hn := by
    have h₀ : After (n-r) (loc (Fin.last n) (S 2)) := (loc_after _ _).weaken (by simp)
    refine (h₀.smul _).add ?_
    rw [R.site_charge f.last_spin]
    refine Avoid.sum _ _ fun i hi => ?_
    obtain ⟨h₁,-,h₂⟩ := Finset.mem_filter.mp hi
    have h₃ := hw i.1
    have h₄ := R.mem_inside.mp h₁
    rw [Fin.val_last] at h₂
    exact R.site_place_after _ h₄ (by omega) (by rw [Fin.val_last]; omega)
  bound n hn := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (Experiment.norm_loc_op_le _ _) (abs_nonneg _)
    rw [R.site_charge f.last_spin]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => R.site_place_norm _ (R.mem_inside.mp (Finset.mem_filter.mp hi).1)).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi : Set.InjOn Prod.fst (R.around (n+1) (Fin.last n).val : Set (γ × ℕ)) := by
      intro i hi j hj hij
      obtain ⟨h₁,h₁',h₂⟩ := Finset.mem_filter.mp hi
      obtain ⟨h₃,h₃',h₄⟩ := Finset.mem_filter.mp hj
      have h₅ := R.mem_inside.mp h₁
      have h₆ := R.mem_inside.mp h₃
      rw [Fin.val_last] at h₂ h₄
      rw [hij] at h₂ h₅
      exact Prod.ext hij (by omega)
    exact (Finset.sum_image (f:=fun c => ‖R.term c 2‖) hi).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _)

omit hw [DecidableEq γ] in
/-- The added terms do not contribute to the average at infinite temperature. -/
lemma firstFlux_trace (hη : Isotropic η S) (n : ℕ) : ntr (R.firstFlux κ f n * ∑ i : Fin (n+1), loc i (S 2)) = ((κ*(ntr (S 2*S 2)).re : ℝ):ℂ) := by
  have h₁ : Commute (loc (0 : Fin (n+1)) f.first) (∑ i : Fin (n+1), loc i (S 2)) := site_total (f.first_spin 2) 0
  have h₂ : ntr (spinDeriv (loc 0 f.first) (R.charge (n+1)) * ∑ i : Fin (n+1), loc i (S 2)) = 0 := by
    have h (X Y Z : Obs d (n+1)) (hc : Commute X Z) : ntr (spinDeriv X Y*Z) = 0 := by
      have h₃ : ntr (X*Y*Z) = ntr (Y*X*Z) := by rw [Matrix.mul_assoc,ntr_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]
      rw [spinDeriv,Matrix.smul_mul,Matrix.sub_mul,ntr_smul,ntr_sub,h₃,sub_self,mul_zero]
    exact h _ _ _ h₁
  rw [firstFlux,Matrix.sub_mul,ntr_sub,h₂,sub_zero,scaled_trace κ (hη.basis_trace 2) (hη.herm 2)]

end Pattern

variable {P : Pattern S γ} {f : Completion S}

/-- The two ends of the commutator of the corrected charge with the energy of the bonds. -/
theorem Pattern.Boundary.global (hη : Isotropic η S) (hB : P.Boundary η f κ m) (hn : m ≤ n) :
    spinDeriv (η.HZ 0 (n+1)) ((P.tagged κ).charge (n+1)) = (P.tagged κ).firstFlux κ f n - (P.tagged κ).lastFlux κ f n := by
  have H : windowH η n 0 (n+1) = η.HZ 0 (n+1) := by
    apply (siteHom Unit _).injective
    change siteHom Unit _ (windowH η n 0 (n+1)) = siteHom Unit _ (η.HZ 0 (n+1))
    rw [← window_energy,interval_energy]
    rfl
  have h := hB.open hη n
  have he := h.ends 0 (n+1) (by omega) le_rfl (by omega) 2
  rw [H,h.site,h.site,Nat.add_sub_cancel,dite_eq_left (Nat.zero_lt_succ _),
    dite_eq_left (Nat.lt_succ_self _),Completion.ends,siteOp,siteOp,Nat.add_sub_cancel,dite_eq_left (Nat.zero_lt_succ _),dite_eq_left (Nat.lt_succ_self _)] at he
  have hd (X Y Z T : Obs d (n+1)) : spinDeriv (X+(Y+Z)) T = spinDeriv X T+(spinDeriv Y T+spinDeriv Z T) := by
    simp only [spinDeriv,Matrix.mul_add,Matrix.add_mul,← smul_add]
    congr 1
    abel
  rw [hd] at he
  have h' := eq_sub_of_add_eq he
  change spinDeriv (η.HZ 0 (n+1)) ((P.tagged κ).charge (n+1)) = (κ:ℂ) • (loc 0 (S 2)-loc (Fin.last n) (S 2)) -
    (spinDeriv (loc 0 f.first) ((P.tagged κ).charge (n+1))+spinDeriv (loc (Fin.last n) f.last) ((P.tagged κ).charge (n+1))) at h'
  rw [h',Pattern.firstFlux,Pattern.lastFlux,smul_sub]
  abel

/-- The overlap of the spin current with the corrected charge of a pattern in the infinite chain. It is the response of the operator at the first sites to a uniform field. -/
def Pattern.coupling (P : Pattern S γ) (f : Completion S) (κ : ℝ) (η : Bond d) (β : ℝ) : ℝ := edgeResponse η β ((P.tagged κ).firstFlux κ f) (S 2)

variable {r : ℕ}

/-- The ends of the corrected charge of a pattern determine its overlap with the current. -/
theorem Pattern.Boundary.flux (hη : Isotropic η S) (hB : P.Boundary η f κ m) (hw : ∀ c, (P.tagged κ).width c ≤ r) :
    EndFlux η (S 2) (κ*(ntr (S 2*S 2)).re) (fun n => (P.tagged κ).charge (n+1)) ((P.tagged κ).firstFlux κ f) ((P.tagged κ).lastFlux κ f) r r
      (‖S 2‖*|κ|+2*‖f.last‖*∑ c, ‖(P.tagged κ).term c 2‖) where
  first := (P.tagged κ).firstFlux_term κ f hw hη
  last := (P.tagged κ).lastFlux_sites κ f hw
  moment n _ := (P.tagged κ).firstFlux_trace κ f hη n
  flux := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hB.global hη hn

end Kpz.ThermalTransport.FiniteRow
