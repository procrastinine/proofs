import Kpz.ThermalCorrected.ChainSides
import Kpz.ThermalCorrected.RatioChange
import Kpz.ThermalCorrected.CutTransfer

/-!
# The energy at a cut and the reference energy

At a cut, the energy of a chain with registers is the energy of the free chain
plus an operator near the cut. The reference energy consists of
the bonds that do not touch a window around the cut. The relative weights of the two
energies are bounded and local around the window, uniformly in the length of the
chain and in the registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n : ℕ}

/-- The bonds that touch an interval of sites or one of its first neighbourhoods. -/
def bondsNear (n p q j : ℕ) : Finset (Fin n) := univ.filter fun b => p ≤ b.val+1+j ∧ b.val < q+j

theorem mem_bondsNear {p q j : ℕ} {b : Fin n} : b ∈ bondsNear n p q j ↔ p ≤ b.val+1+j ∧ b.val < q+j := by simp [bondsNear]

/-- The bonds around an interval of sites. -/
theorem interval_growth (p q : ℕ) : Growth (bondsNear n p q) (between (n+1) p q) 2 where
  near j b hb b' h₁ h₂ := by
    rw [mem_bondsNear] at *
    omega
  touch b hb := by
    rw [mem_between,mem_between] at hb
    rw [mem_bondsNear]
    simp only [Fin.val_castSucc,Fin.val_succ] at hb
    omega
  card j := by
    have h₁ : bondsNear n p q (j+1) \ bondsNear n p q j ⊆ univ.filter fun b : Fin n => b.val = p-1-(j+1) ∨ b.val = q+j := by
      intro b hb
      rw [mem_sdiff,mem_bondsNear,mem_bondsNear] at hb
      rw [mem_filter]
      refine ⟨mem_univ _,?_⟩
      omega
    refine (card_le_card h₁).trans ?_
    refine (card_le_card_of_injOn (t:=({p-1-(j+1),q+j} : Finset ℕ)) Fin.val (fun b hb => ?_) (fun _ _ _ _ h => Fin.ext h)).trans card_le_two
    rw [mem_coe,mem_filter] at hb
    rw [mem_coe,mem_insert,mem_singleton]
    exact hb.2
  full := ⟨p+n,eq_univ_of_forall fun b => by
    rw [mem_bondsNear]
    have := b.isLt
    omega⟩

theorem bondsNear_card (p q : ℕ) : (bondsNear n p q 0).card ≤ q-p+1 := by
  have h₁ : (bondsNear n p q 0).card ≤ (Finset.Ico (p-1) q).card := by
    refine card_le_card_of_injOn Fin.val (fun b hb => ?_) (fun _ _ _ _ h => Fin.ext h)
    rw [mem_coe,mem_bondsNear] at hb
    rw [mem_coe,Finset.mem_Ico]
    omega
  refine h₁.trans ?_
  rw [Nat.card_Ico]
  omega

theorem region_between (p q k : ℕ) : Growth.region (bondsNear n p q) (between (n+1) p q) k ⊆ between (n+1) (p-(k+1)) (q+k+1) := by
  intro i hi
  rw [mem_between]
  rcases mem_union.mp hi with hi | hi
  · rw [mem_between] at hi
    omega
  · obtain ⟨b,hb,hh⟩ := mem_touched.mp hi
    rw [mem_bondsNear] at hb
    omega

variable [NeZero d] (η : Bond d)

/-- The energy of the bonds before a site. -/
def energyBefore (n p : ℕ) : Obs d (n+1) := bondEnergy η (univ.filter fun b : Fin n => b.val+1 < p)

/-- The energy of the bonds after a site. -/
def energyAfter (n q : ℕ) : Obs d (n+1) := bondEnergy η (univ.filter fun b : Fin n => q ≤ b.val)

/-- The energy of the bonds that touch an interval. -/
def energyNear (n p q : ℕ) : Obs d (n+1) := bondEnergy η (bondsNear n p q 0)

theorem outer_energy (o m : ℕ) : Outer o m (energyBefore η n o) (energyAfter η n (o+m)) where
  herm := bondEnergy_herm η _
  herm' := bondEnergy_herm η _
  before j hj := bondEnergy_nonlocal η _ fun b hb => by
    rw [mem_filter] at hb
    omega
  after j hj := bondEnergy_nonlocal η _ fun b hb => by
    rw [mem_filter] at hb
    omega

/-- The energy outside the window is the energy of a set of bonds. -/
theorem energy_outside {p q : ℕ} (h : p ≤ q) : energyBefore η n p+energyAfter η n q =
    bondEnergy η (univ.filter fun b : Fin n => b.val+1 < p ∨ q ≤ b.val) := by
  rw [energyBefore,energyAfter,bondEnergy,bondEnergy,bondEnergy,filter_or,sum_union]
  refine disjoint_left.mpr fun b hb hb' => ?_
  rw [mem_filter] at hb hb'
  omega

theorem energy_parts {p q : ℕ} (h : p ≤ q) : energyBefore η n p+energyAfter η n q+energyNear η n p q = bondEnergy η univ := by
  rw [energy_outside η h,energyNear,bondEnergy,bondEnergy,bondEnergy,← sum_union]
  · congr 1
    ext b
    rw [mem_union,mem_filter,mem_bondsNear]
    simp only [mem_univ,true_and,iff_true]
    omega
  · refine disjoint_left.mpr fun b hb hb' => ?_
    rw [mem_filter] at hb
    rw [mem_bondsNear] at hb'
    omega

/-- The reference energy of a window. -/
def reference (α : Type) [Fintype α] [DecidableEq α] (n p q : ℕ) : Joint α d (n+1) :=
  siteHom α _ (energyBefore η n p+energyAfter η n q)

theorem reference_eq (α : Type) [Fintype α] [DecidableEq α] {p q : ℕ} (h : p ≤ q) : reference η α n p q =
    siteHom α _ (bondEnergy η univ)+-siteHom α _ (energyNear η n p q) := by
  rw [reference,← energy_parts η h,map_add (siteHom α _) (_+_)]
  abel

theorem near_sites (α : Type) [Fintype α] [DecidableEq α] (p q : ℕ) :
    OnSites (between (n+1) (p-1) (q+1)) (-siteHom α _ (energyNear η n p q)) := by
  refine (bonds_sites η fun b hb => ?_).neg
  rw [mem_bondsNear] at hb
  rw [mem_between,mem_between]
  simp only [Fin.val_castSucc,Fin.val_succ]
  omega

theorem near_norm (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (p q : ℕ) :
    ‖-siteHom α _ (energyNear η n p q)‖ ≤ (q-p+1:ℕ)*‖η.h‖ := by
  rw [norm_neg]
  refine (norm_siteHom α _).trans ((bondEnergy_norm η _).trans ?_)
  have := bondsNear_card (n:=n) p q
  gcongr

/-- An approximation of the change from the reference state to the state of a cut that acts near the window. -/
def nearShift (α : Type) [Fintype α] [DecidableEq α] (p q : ℕ) (β : ℝ) (V : Joint α d (n+1)) (j : ℕ) : Joint α d (n+1) :=
  layerRatio η univ (bondsNear n (p-1) (q+1)) β V (-siteHom α _ (energyNear η n p q)) j

/-- An approximation of the change in the opposite direction. -/
def nearShift' (α : Type) [Fintype α] [DecidableEq α] (p q : ℕ) (β : ℝ) (V : Joint α d (n+1)) (j : ℕ) : Joint α d (n+1) :=
  layerRatio η univ (bondsNear n (p-1) (q+1)) β (-siteHom α _ (energyNear η n p q)) V j

/-- The bounds for the relative weights on the chain, on the layers, and for their difference. -/
theorem ratio_total (t B : ℝ) (r M : ℕ) {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ (X Y : Joint α d (n+1)), OnSites A X → OnSites A Y → ‖X‖ ≤ B → ‖Y‖ ≤ B →
        ∀ (S S' : Finset (Fin n)) (s : ℝ), |s| ≤ |t| → ∀ k : ℕ,
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (energyRatio η S t X Y)‖ ≤ C ∧
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X Y k)‖ ≤ C ∧
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (energyRatio η S t X Y-layerRatio η S U t X Y k)‖ ≤ C*(1/q)^k := by
  obtain ⟨C,hC,h⟩ := ratio_local η t B r M hq
  refine ⟨2*C,by positivity,fun {n α} _ _ _ {U A} hg hr X Y hX hY hXn hYn S S' s hs k => ⟨?_,?_,?_⟩⟩
  · have h₁ := h hg hr X Y hX hY hXn hYn S S' s hs 0
    rw [pow_zero,mul_one] at h₁
    have h₂ : energyRatio η S t X Y = (energyRatio η S t X Y-layerRatio η S U t X Y 0)+layerRatio η S U t X Y 0 := by abel
    rw [h₂]
    have h₃ (P Q : Joint α d (n+1)) : imaginary (siteHom α _ (bondEnergy η S')) s (P+Q) =
        imaginary (siteHom α _ (bondEnergy η S')) s P+imaginary (siteHom α _ (bondEnergy η S')) s Q := by
      rw [imaginary,Matrix.mul_add,Matrix.add_mul]
      rfl
    rw [h₃]
    exact (norm_add_le _ _).trans (by linarith [h₁.1,h₁.2])
  · exact (h hg hr X Y hX hY hXn hYn S S' s hs k).1.trans (by linarith)
  · refine (h hg hr X Y hX hY hXn hYn S S' s hs k).2.trans ?_
    have : 0 ≤ (1/q)^k := by positivity
    nlinarith

/-- Two energies that differ near a set of sites have comparable norms, and their relative weight has local approximations. -/
theorem ratio_compare (β B : ℝ) (r M : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ {X Y : Joint α d (n+1)}, OnSites A X → OnSites A Y → ‖X‖ ≤ B → ‖Y‖ ≤ B → Xᴴ = X → Yᴴ = Y →
        (∀ Z, thermalNorm (siteHom α _ (bondEnergy η univ)+X) β Z ≤ c*thermalNorm (siteHom α _ (bondEnergy η univ)+Y) β Z) ∧
        ‖partition (siteHom α _ (bondEnergy η univ)+X) β/partition (siteHom α _ (bondEnergy η univ)+Y) β‖ ≤ c ∧ ∀ j : ℕ,
          ‖layerRatio η univ U β X Y j‖ ≤ c ∧
          ‖shift (siteHom α _ (bondEnergy η univ)+X) (siteHom α _ (bondEnergy η univ)+Y) β-layerRatio η univ U β X Y j‖ ≤ c*(1/q)^j := by
  obtain ⟨c₁,h₁,k₁⟩ := ratio_total η β B r M hq
  obtain ⟨c₂,h₂,k₂⟩ := ratio_total η (-β) B r M hq
  obtain ⟨c₃,h₃,k₃⟩ := ratio_total η (-(β/2)) B r M hq
  have h₄ : 0 ≤ c₃*Real.sqrt c₂ := by positivity
  refine ⟨c₁+c₂+c₃*Real.sqrt c₂+1,by linarith,fun {n α} _ _ _ {U A} hg hr {X Y} hX hY hXn hYn hXh hYh => ?_⟩
  let c := c₁+c₂+c₃*Real.sqrt c₂+1
  let H := siteHom α (Cfg d (n+1)) (bondEnergy η univ)+Y
  let K := siteHom α (Cfg d (n+1)) (bondEnergy η univ)+X
  have hHh : Hᴴ = H := by rw [conjTranspose_add,conjTranspose_siteHom,bondEnergy_herm,hYh]
  have hKh : Kᴴ = K := by rw [conjTranspose_add,conjTranspose_siteHom,bondEnergy_herm,hXh]
  have r₁ (t : ℝ) : relative H K t = energyRatio η univ (-t) Y X := by rw [energyRatio,neg_neg]; rfl
  have r₂ (t : ℝ) : relative K H t = energyRatio η univ (-t) X Y := by rw [energyRatio,neg_neg]; rfl
  have e₀ (Z : Joint α d (n+1)) : imaginary (siteHom α _ (bondEnergy η (univ : Finset (Fin n)))) 0 Z = Z := by
    rw [imaginary,neg_zero,weight_zero,Matrix.one_mul,Matrix.mul_one]
  have l₁ := k₁ hg hr X Y hX hY hXn hYn
  have z (t : ℝ) : |(0:ℝ)| ≤ |t| := by rw [abs_zero]; exact abs_nonneg _
  have hb₁ : RatioBound H K β c₂ := ⟨by rw [r₁]; simpa only [e₀] using (k₂ hg hr Y X hY hX hYn hXn univ univ 0 (z _) 0).1,
    by rw [r₂]; simpa only [e₀] using (k₂ hg hr X Y hX hY hXn hYn univ univ 0 (z _) 0).1⟩
  have hb₂ : RatioBound H K (β/2) c₃ := ⟨by rw [r₁]; simpa only [e₀] using (k₃ hg hr Y X hY hX hYn hXn univ univ 0 (z _) 0).1,
    by rw [r₂]; simpa only [e₀] using (k₃ hg hr X Y hX hY hXn hYn univ univ 0 (z _) 0).1⟩
  have hc₁ : c₁ ≤ c := by simp only [c]; linarith
  refine ⟨fun Z => ?_,?_,fun j => ⟨?_,?_⟩⟩
  · exact (hb₁.compare hb₂ hHh hKh Z).trans (mul_le_mul_of_nonneg_right (by linarith) (thermalNorm_nonneg _ _ _))
  · rw [← Auxiliary.normalizer]
    exact (norm_gibbs_le _ _ _ hHh).trans (hb₁.forward.trans (by linarith))
  · simpa only [e₀] using ((l₁ univ univ 0 (z _) j).2.1.trans hc₁)
  · change ‖energyRatio η univ β X Y-layerRatio η univ U β X Y j‖ ≤ _
    simpa only [e₀] using ((l₁ univ univ 0 (z _) j).2.2.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity)))

/-- The energy of a cut is close to the reference energy, uniformly in the chain and in the registers. -/
theorem cut_close (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {o : ℕ} {V : Joint α d (n+1)}, Vᴴ = V → OnSites (between (n+1) o (o+m)) V → ‖V‖ ≤ B →
      Close (reference η α n o (o+m)) (siteHom α _ (bondEnergy η univ)+V) β c ∧ ∀ j : ℕ,
        ‖nearShift η α o (o+m) β V j‖ ≤ c ∧ ‖nearShift' η α o (o+m) β V j‖ ≤ c ∧
        ‖shift (siteHom α _ (bondEnergy η univ)+V) (reference η α n o (o+m)) β-nearShift η α o (o+m) β V j‖ ≤ c*(1/q)^j ∧
        ‖shift (reference η α n o (o+m)) (siteHom α _ (bondEnergy η univ)+V) β-nearShift' η α o (o+m) β V j‖ ≤ c*(1/q)^j ∧
        (∀ F : Matrix α α ℂ, ‖imaginary (reference η α n o (o+m)) (β/2) ⁅auxHom α (Cfg d (n+1)) F,nearShift η α o (o+m) β V j⁆‖ ≤
          c*‖⁅auxHom α (Cfg d (n+1)) F,V⁆‖) ∧
        (∀ X : Joint α d (n+1), thermalNorm (reference η α n o (o+m)) β (X*nearShift η α o (o+m) β V j) ≤
          c*thermalNorm (reference η α n o (o+m)) β X) := by
  let b := max B ((m+1:ℕ)*‖η.h‖)
  obtain ⟨c₀,h₀,k₀⟩ := ratio_compare η β b (m+3) 2 hq
  obtain ⟨c₁,h₁,k₁⟩ := ratio_total η β b (m+3) 2 hq
  obtain ⟨c₄,h₄,k₄⟩ := ratio_commutator η β b (m+3) 2
  let c := c₀+c₁+c₄
  have hc₀ : c₀ ≤ c := by simp only [c]; linarith
  have hc₁ : c₁ ≤ c := by simp only [c]; linarith
  have hc₄ : c₄ ≤ c := by simp only [c]; linarith
  refine ⟨c,h₀.trans hc₀,fun {n α} _ _ _ {o V} hV hs hn => ?_⟩
  let Y := -siteHom α (Cfg d (n+1)) (energyNear η n o (o+m))
  let H := reference η α n o (o+m)
  let K := siteHom α (Cfg d (n+1)) (bondEnergy η univ)+V
  have hg := interval_growth (n:=n) (o-1) (o+m+1)
  have hr : (bondsNear n (o-1) (o+m+1) 0).card ≤ m+3 := (bondsNear_card _ _).trans (by omega)
  have hYs : OnSites (between (n+1) (o-1) (o+m+1)) Y := near_sites η α o (o+m)
  have hVs : OnSites (between (n+1) (o-1) (o+m+1)) V := hs.mono (between_mono (by omega) (by omega))
  have hYn : ‖Y‖ ≤ b := (near_norm η α o (o+m)).trans (le_max_of_le_right (by rw [Nat.add_sub_cancel_left]))
  have hVn : ‖V‖ ≤ b := hn.trans (le_max_left _ _)
  have hYh : Yᴴ = Y := by
    rw [conjTranspose_neg,conjTranspose_siteHom,energyNear,bondEnergy_herm]
    rfl
  have hH : H = siteHom α _ (bondEnergy η univ)+Y := reference_eq η α (by omega)
  have hH' : H = siteHom α _ (bondEnergy η (univ.filter fun b : Fin n => b.val+1 < o ∨ o+m ≤ b.val)) := by
    change siteHom α _ (_+_) = _
    rw [energy_outside η (by omega)]
  have hHh : Hᴴ = H := by rw [hH',conjTranspose_siteHom,bondEnergy_herm]
  have hKh : Kᴴ = K := by rw [conjTranspose_add,conjTranspose_siteHom,bondEnergy_herm,hV]
  have s₁ : shift K H β = energyRatio η univ β V Y := by rw [hH]; rfl
  have s₂ : shift H K β = energyRatio η univ β Y V := by rw [hH]; rfl
  have m₁ := k₀ hg hr hVs hYs hVn hYn hV hYh
  have m₂ := k₀ hg hr hYs hVs hYn hVn hYh hV
  rw [← hH] at m₁ m₂
  have l₁ := k₁ hg hr V Y hVs hYs hVn hYn
  have l₂ := k₁ hg hr Y V hYs hVs hYn hVn
  have hh : |β/2| ≤ |β| := by rw [abs_div,abs_two]; linarith [abs_nonneg β]
  have hright {G : Joint α d (n+1)} (hG : ‖imaginary H (β/2) G‖ ≤ c₁) (X : Joint α d (n+1)) : thermalNorm H β (X*G) ≤ c*thermalNorm H β X :=
    (thermalNorm_right H β X G hHh).trans (mul_le_mul_of_nonneg_right (hG.trans hc₁) (thermalNorm_nonneg _ _ _))
  have hq' (j : ℕ) : 0 ≤ (1/q)^j := by positivity
  refine ⟨⟨hHh,hKh,h₀.trans hc₀,fun X => ?_,fun X => ?_,hright ?_,hright ?_,?_,?_⟩,fun j => ⟨?_,?_,?_,?_,fun F => ?_,hright ?_⟩⟩
  · exact (m₁.1 X).trans (mul_le_mul_of_nonneg_right hc₀ (thermalNorm_nonneg _ _ _))
  · exact (m₂.1 X).trans (mul_le_mul_of_nonneg_right hc₀ (thermalNorm_nonneg _ _ _))
  · rw [s₁,hH']
    exact (l₁ univ _ (β/2) hh 0).1
  · rw [s₂,hH']
    exact (l₂ univ _ (β/2) hh 0).1
  · have h₃ := k₁ hg hr V Y hVs hYs hVn hYn univ univ 0 (by rw [abs_zero]; exact abs_nonneg _) 0
    rw [s₁]
    have e₀ (X : Joint α d (n+1)) : imaginary (siteHom α _ (bondEnergy η (univ : Finset (Fin n)))) 0 X = X := by
      rw [imaginary,neg_zero,weight_zero,Matrix.one_mul,Matrix.mul_one]
    rw [e₀] at h₃
    exact h₃.1.trans hc₁
  · exact m₁.2.1.trans hc₀
  · exact (m₁.2.2 j).1.trans hc₀
  · exact (m₂.2.2 j).1.trans hc₀
  · exact (m₁.2.2 j).2.trans (mul_le_mul_of_nonneg_right hc₀ (hq' j))
  · exact (m₂.2.2 j).2.trans (mul_le_mul_of_nonneg_right hc₀ (hq' j))
  · change ‖imaginary H (β/2) _‖ ≤ _
    rw [hH']
    have hF : Commute (auxHom α (Cfg d (n+1)) F) Y := Commute.neg_right (aux_site_comm F _)
    exact (k₄ hg hr V Y hVs hYs hVn hYn F hF univ _ (β/2) hh j).trans (mul_le_mul_of_nonneg_right hc₄ (norm_nonneg _))
  · rw [hH']
    exact (l₁ univ _ (β/2) hh j).2.1

end Kpz.ThermalCorrected
