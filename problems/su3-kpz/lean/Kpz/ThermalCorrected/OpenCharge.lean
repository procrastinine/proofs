import Kpz.ThermalCorrected.PhysicalEnds
import Kpz.ThermalCorrected.IsotropicWave
import Kpz.ThermalCorrected.Completion

/-!
# The spin commutator on finite windows

Single-site shifts are normalized here to the end spin times its
coupling constant. Their coefficients are free in the local test. The energy of a window
contains the complete terms at its two ends.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}

open Kpz.Yangian.Corrected.Symmetric
variable {ν : ℕ → ω} {κ : ℝ}


structure OpenCharge (η : Bond d) (S : Cartesian (One d)) (f : Completion S)
    (F : Family ω (Obs d (n+1))) (A : Finset ω) (ν : ℕ → ω) (κ : ℝ) (m : ℕ) :
    Prop extends RealSpins S F A where
  isotropic : Isotropic η S
  member : ∀ a ≤ n, ν a ∈ A
  start : ∀ a ≤ n, F.lo (ν a) = a
  stop : ∀ a ≤ n, F.hi (ν a) = a+1
  shift : ∀ a ≤ n, ∀ z, F.z (ν a) z = (κ:ℂ) • F.S a z
  ends : ∀ l j, l + m ≤ j → j ≤ n+1 → l < j → ∀ z,
    spinDeriv (windowH η n l j + f.ends n l j) (F.corrected A l j z) =
      (κ:ℂ) • (F.S l z - F.S (j-1) z)

variable {f : Completion S}

lemma OpenCharge.tagged (h : OpenCharge η S f F A ν κ m) {y : ℕ}
    (hl : l ≤ y) (hy : y < j) (hj : j ≤ n+1) : ν y ∈ F.active A l j := by
  have he : y ≤ n := by omega
  exact mem_filter.mpr ⟨h.member y he,by rw [h.start y he,h.stop y he];omega⟩

lemma OpenCharge.placed (h : OpenCharge η S f F A ν κ m)
    (hl : l + m ≤ j) (hj : j ≤ n+1) (h' : l < j) :
    F.Placed A l j (windowH η n l j + f.ends n l j) (ν l) (ν (j-1)) where
  enter := h.tagged le_rfl h' hj
  leave := h.tagged (by omega) (by omega) hj
  total a := (h.toRealSpins.window_spin _ _ a (h.isotropic.conserves _) h'.le hj).add_left (f.ends_spin h.toRealSpins _ _ _ _ a)
  boundary a := by
    rw [h.shift _ (by omega),h.shift _ (by omega),← smul_sub]
    exact h.ends l j hl hj h' a
  selfadjoint := by rw [conjTranspose_add,window_star,f.ends_star]
  left := h.start _ (by omega)
  left_width := h.stop _ (by omega)
  right := by rw [h.start _ (by omega)];omega
  right_width := by rw [h.stop _ (by omega)];omega

variable [DecidableEq ω]

/-- The constant for the errors of the train identity on a window. The second part comes from the terms that complete the energy at the two ends. -/
def windowPrice (η : Bond d) (f : Completion S) (L p : ℕ) (K : ℝ) :=
  Family.trainPrice L p K (L * ‖η.h‖+f.size)+2*((L:ℝ)+1)*Family.cost L p K*f.size

lemma windowPrice_parts (η : Bond d) (f : Completion S) (L p : ℕ) (K : ℝ) : 0 ≤ windowPrice η f L p K ∧ Family.cost L p K ≤ windowPrice η f L p K := by
  have h₁ := Family.cost_nonneg L p K
  have h₂ := f.size_nonneg
  have h₃ : Family.cost L p K ≤ Family.trainPrice L p K (L * ‖η.h‖+f.size) := Family.price_le _ _ _ (by positivity)
  have h₄ : 0 ≤ 2*((L:ℝ)+1)*Family.cost L p K*f.size := by positivity
  unfold windowPrice
  exact ⟨by linarith,by linarith⟩

lemma windowPrice_nonneg (η : Bond d) (f : Completion S) (L p : ℕ) (K : ℝ) : 0 ≤ windowPrice η f L p K := (windowPrice_parts η f L p K).1

/-- The term of a row at its first sites. The completion contributes its change by the matrix of these sites. -/
def startTerm (U : F.Intervals A L K p s) (hu : |x| ≤ 1/2) (ν : ℕ → ω) (f : Completion S) (w l : ℕ) : Joint (SymIdx 2 s) d (n+1) :=
  F.entrance A p s w l x (ν l)+firstTurn (U.realRows hu) l w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first))

/-- The term of a row at its last sites. -/
def stopTerm (U : F.Intervals A L K p s) (hu : |x| ≤ 1/2) (ν : ℕ → ω) (f : Completion S) (w j : ℕ) : Joint (SymIdx 2 s) d (n+1) :=
  F.exitTerm A p s w j x (ν (j-1))+lastTurn (U.realRows hu) j w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last))

omit [NeZero d] in
/-- The rows of an interval commute with an operator at a site outside the interval. -/
lemma RealSpins.row_site (h : RealSpins S F A) (ht : F.Tested A r) (U : F.Intervals A L K p s) (hu : |x| ≤ 1/2) (q : One d) {a i k : ℕ} (ha : a < i ∨ k ≤ a) :
    Commute (U.realRows hu i k : Joint (SymIdx 2 s) d (n+1)) (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n a q)) := by
  rcases Nat.lt_or_ge k i with hik | hik
  · have h₀ : (U.realRows hu i k : Joint (SymIdx 2 s) d (n+1)) = 1 := U.elsewhere i k (by omega) x
    rw [h₀]
    exact Commute.one_left _
  · by_cases hx : a < n+1
    · have h₁ : (SU (SymIdx 2 s) (⟨a,hx⟩ : Fin (n+1))).Comm (U.realRows hu i k : Joint (SymIdx 2 s) d (n+1)) := h.local_rows ht U hu i k hik ⟨a,hx⟩ ha
      have h₂ : siteOp n a q = loc ⟨a,hx⟩ q := dite_eq_left hx
      rw [h₂]
      exact SU_comm_siteHom h₁ q
    · have h₂ : siteOp n a q = 0 := dite_eq_right hx
      rw [h₂,map_zero]
      exact Commute.zero_right _

theorem OpenCharge.train (h : OpenCharge η S f F A ν κ m) (ht : F.Tested A r)
    (hw : F.Windows A L K) (U : F.Intervals A L K p s)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hu : |x| ≤ 1/2) (hx : |x| ≤ b/2) (hp : 0 < p) (hr : 0 < r)
    (ht' : 2*p*r+1 ≤ w) (hw' : m ≤ w) (hl : l+w ≤ j) (hj : j ≤ n+1) (hL : j-l ≤ L) :
    let T := energy (incrementAt η (SymIdx 2 s) n) l j
    let V := U.value l j x
    ‖V * (T + startTerm U hu ν f w l) - (T + stopTerm U hu ν f w j) * V‖ ≤ windowPrice η f L p K / (s:ℝ)^p := by
  intro T V
  have hpr : 0 < 2*p*r := by positivity
  have hc := Family.cost_nonneg L p K
  have hε : 0 ≤ Family.cost L p K/(s:ℝ)^p := by positivity
  have hdiff (i i' : ℕ) (hi : i+(w-1) ≤ i') (hi' : i'+1-i ≤ L) := U.difference ht hw hR (d:=w-1) (by omega) (by omega) hu hx hi hi'
  have h₁ := (h.placed (by omega) hj (by omega : l < j)).train U ht hw hR hs hx ht' hl hL (D:=L * ‖η.h‖+f.size)
    ((norm_add_le _ _).trans (add_le_add ((window_cost η n l j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (norm_nonneg _))) (f.ends_norm n l j)))
  dsimp only at h₁
  rw [map_add,← window_energy,Completion.ends,map_add] at h₁
  have h₂ := complete_train (P:=U.realRows hu) (d:=w-1) (by omega) hl hε (fun i hi hi' => hdiff l i hi (by omega))
    (by
      have := hdiff l (j-1) (by omega) (by omega)
      rwa [show j-1-(w-1) = j-w by omega] at this)
    (fun i k hi => h.toRealSpins.row_site ht U hu f.first (.inl hi)) (fun i => h.toRealSpins.row_site ht U hu f.last (.inr le_rfl)) h₁
  refine h₂.trans ?_
  have h₃ : ((j-l : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  have h₄ : ‖siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)‖ ≤ ‖f.first‖ := (norm_siteHom _ _).trans (siteOp_norm _ _ _)
  have h₅ : ‖siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)‖ ≤ ‖f.last‖ := (norm_siteHom _ _).trans (siteOp_norm _ _ _)
  have h₆ : 2*((j-l : ℕ) : ℝ)*(Family.cost L p K/(s:ℝ)^p)*‖siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)‖ ≤ 2*((L:ℝ)+1)*(Family.cost L p K/(s:ℝ)^p)*‖f.first‖ := by
    gcongr
    linarith
  have h₇ : 2*(Family.cost L p K/(s:ℝ)^p)*‖siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)‖ ≤ 2*((L:ℝ)+1)*(Family.cost L p K/(s:ℝ)^p)*‖f.last‖ := by
    have : (2:ℝ) ≤ 2*((L:ℝ)+1) := by linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
    gcongr
  refine (add_le_add (add_le_add le_rfl h₆) h₇).trans (le_of_eq ?_)
  rw [windowPrice,Completion.size]
  ring

section Ends
variable (U : F.Intervals A L K p s) (hu : |x| ≤ 1/2) (ν : ℕ → ω) (f : Completion S)

variable {U hu ν f} in
lemma start_commutes {l : ℕ} {Z : Joint (SymIdx 2 s) d (n+1)} (h₁ : Commute (F.entrance A p s w l x (ν l)) Z) (h₂ : Commute (U.realRows hu l (l+w) : Joint (SymIdx 2 s) d (n+1)) Z)
    (h₃ : Commute (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)) Z) : Commute (startTerm U hu ν f w l) Z := h₁.add_left (firstTurn_commutes h₂ h₃)

variable {U hu ν f} in
lemma stop_commutes {j : ℕ} {Z : Joint (SymIdx 2 s) d (n+1)} (h₁ : Commute (F.exitTerm A p s w j x (ν (j-1))) Z) (h₂ : Commute (U.realRows hu (j-w) j : Joint (SymIdx 2 s) d (n+1)) Z)
    (h₃ : Commute (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)) Z) : Commute (stopTerm U hu ν f w j) Z := h₁.add_left (lastTurn_commutes h₂ h₃)

variable {f} in
omit [DecidableEq ω] in
lemma siteOp_apart (q : One d) {l : ℕ} {y : Fin (n+1)} (hy : y.val ≠ l) (a c : Fin d) :
    Commute (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l q)) (siteHom (SymIdx 2 s) (Cfg d (n+1)) ((siteMU y).E a c)) := by
  have h₁ : Commute (siteOp n l q) ((siteMU y).E a c) := siteOp_outside q hy a c
  exact h₁.map _

/-- The term at the first sites acts only there. -/
lemma RealSpins.start_sites (h : RealSpins S F A) (ht : F.Tested A r) (hw : 0 < w) (l : ℕ) {y : Fin (n+1)} (hy : y.val < l ∨ l+w ≤ y.val) :
    (SU (SymIdx 2 s) y).Comm (startTerm U hu ν f w l) := by
  intro a c
  have ha := h.away (l:=l) (j:=l+w) y hy a c
  exact (start_commutes ((ht.end_passive ha (by omega) p s x).entrance _).symm (U.passive ht ha (x:=(x:ℂ)) (by simpa using hu)).symm (siteOp_apart f.first (by omega) a c)).eq

/-- The term at the last sites acts only there. -/
lemma RealSpins.stop_sites (h : RealSpins S F A) (ht : F.Tested A r) (hw : 0 < w) {j : ℕ} (hj : 0 < j) {y : Fin (n+1)} (hy : y.val < j-w ∨ j ≤ y.val) :
    (SU (SymIdx 2 s) y).Comm (stopTerm U hu ν f w j) := by
  intro a c
  have ha := h.away (l:=j-w) (j:=j) y hy a c
  exact (stop_commutes ((ht.end_passive ha (by omega) p s x).exitTerm _).symm (U.passive ht ha (x:=(x:ℂ)) (by simpa using hu)).symm (siteOp_apart f.last (by omega) a c)).eq

omit [NeZero d] in
lemma site_star {Z : Obs d (n+1)} (hZ : Zᴴ = Z) : star (siteHom (SymIdx 2 s) (Cfg d (n+1)) Z) = siteHom (SymIdx 2 s) (Cfg d (n+1)) Z := by
  rw [star_eq_conjTranspose,conjTranspose_siteHom,hZ]

/-- The two end terms are Hermitian. -/
lemma start_herm (w l : ℕ) : (startTerm U hu ν f w l)ᴴ = startTerm U hu ν f w l := by
  have h₁ : (F.entrance A p s w l x (ν l))ᴴ = F.entrance A p s w l x (ν l) := herm_fixed (F.incoming A p s l (l+w) x (ν l) (-Complex.I))
  have h₂ : (firstTurn (U.realRows hu) l w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)))ᴴ = firstTurn (U.realRows hu) l w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)) := firstTurn_star (U.realRows hu) l w (site_star (s:=s) (siteOp_star n l f.first_herm))
  rw [startTerm,conjTranspose_add,h₁,h₂]

lemma stop_herm (w j : ℕ) : (stopTerm U hu ν f w j)ᴴ = stopTerm U hu ν f w j := by
  have h₁ : (F.exitTerm A p s w j x (ν (j-1)))ᴴ = F.exitTerm A p s w j x (ν (j-1)) := herm_fixed (-F.outgoing A p s (j-w) j x (ν (j-1)) Complex.I)
  have h₂ : (lastTurn (U.realRows hu) j w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)))ᴴ = lastTurn (U.realRows hu) j w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)) := lastTurn_star (U.realRows hu) j w (site_star (s:=s) (siteOp_star n (j-1) f.last_herm))
  rw [stopTerm,conjTranspose_add,h₁,h₂]

omit [DecidableEq ω] in
/-- The parts of the end terms that come from the completion have bounded norm. -/
lemma turn_norms (w l j : ℕ) :
    ‖firstTurn (U.realRows hu) l w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first))‖+
      ‖lastTurn (U.realRows hu) j w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last))‖ ≤ 2*f.size := by
  have h₁ := (firstTurn_size (U.realRows hu) l w _).trans (mul_le_mul_of_nonneg_left ((norm_siteHom (SymIdx 2 s) _).trans (siteOp_norm n l f.first)) zero_le_two)
  have h₂ := (lastTurn_size (U.realRows hu) j w _).trans (mul_le_mul_of_nonneg_left ((norm_siteHom (SymIdx 2 s) _).trans (siteOp_norm n (j-1) f.last)) zero_le_two)
  rw [Completion.size,mul_add]
  exact add_le_add h₁ h₂

lemma ends_size (ht : F.Tested A r) (hw : F.Windows A L K) (hR : Ready L K b p s) (hs : 4 ≤ s) (hwL : w ≤ L) (hx : |x| ≤ b/2) (l j : ℕ) :
    ‖startTerm U hu ν f w l‖+‖stopTerm U hu ν f w j‖ ≤ 4*Family.variationCost L K/s+2*f.size := by
  have hx' : ‖(x:ℂ)‖ < b := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith [hR.positive]
  have h₁ := ht.placement_size hw hR hs hwL hx' l j (ν l) (ν (j-1))
  have h₂ := turn_norms U hu f w l j
  have h₃ := norm_add_le (F.entrance A p s w l x (ν l)) (firstTurn (U.realRows hu) l w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n l f.first)))
  have h₄ := norm_add_le (F.exitTerm A p s w j x (ν (j-1))) (lastTurn (U.realRows hu) j w (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n (j-1) f.last)))
  rw [startTerm,stopTerm]
  linarith

/-- The term at the first sites of a chain conserves the spin of the register and the chain. -/
lemma RealSpins.start_spin (h : RealSpins S F A) (ht : F.Tested A r) (hw : w ≤ n+1) (a : Fin 3) :
    Commute (startTerm U hu ν f w 0) (auxHom _ _ (Symmetric.spin s a) + siteHom (SymIdx 2 s) _ (∑ j : Fin (n+1), loc j (S a))) := by
  have h₁ := h.exchange ht p s x (ν 0) hw a
  refine start_commutes h₁ ?_ ?_
  · have h₂ : Commute (U.realRows hu 0 (0+w) : Joint (SymIdx 2 s) d (n+1)) (combinedSpin s (Q F.S 0 (0+w)) a) := (U.rotates ht 0 (0+w) (x:=(x:ℂ)) (by simpa using hu) a).symm
    have h₃ : Commute (U.realRows hu 0 (0+w) : Joint (SymIdx 2 s) d (n+1)) (siteHom (SymIdx 2 s) _ (Q F.S (0+w) (n+1) a)) := by
      rw [Q,Finset.sum_apply,map_sum]
      refine Commute.sum_right _ _ _ fun j hj => ?_
      exact (U.passive ht (spin_away (F:=F) (A:=A) (l:=0) (j:=0+w) (i:=j) (.inr (mem_Ico.mp hj).1) a) (x:=(x:ℂ)) (by simpa using hu)).symm
    have heq : Q F.S 0 (n+1) = Q F.S 0 (0+w) + Q F.S (0+w) (n+1) :=
      (sum_Ico_consecutive F.S (by omega : 0 ≤ 0+w) (by omega : 0+w ≤ n+1)).symm
    rw [← h.sum,heq,Pi.add_apply,map_add,← add_assoc]
    exact h₂.add_right h₃
  · have h₂ : Commute (siteHom (SymIdx 2 s) (Cfg d (n+1)) (siteOp n 0 f.first)) (auxHom (SymIdx 2 s) (Cfg d (n+1)) (Symmetric.spin s a)) := (aux_site_comm _ _).symm
    refine h₂.add_right ?_
    rw [← h.sum]
    exact Commute.map (h.siteOp_spin f.first_spin 0 0 (n+1) a) (siteHom (SymIdx 2 s) (Cfg d (n+1)))

end Ends

end Kpz.ThermalTransport.FiniteRow
