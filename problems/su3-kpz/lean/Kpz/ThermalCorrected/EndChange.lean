import Kpz.ThermalCorrected.WaveExchange
import Kpz.ThermalRegister.TracePair

/-!
# Changing the end of a chain

Two energies of a chain with registers that differ by bounded operators near one end give states that are equivalent
for the estimates in the middle of the chain. An operator that is orthogonal to all the operators on the side of this end in one
state has the same property in the other state. In the original coordinates the energies of any two lists of registers differ near the left end,
and in the coordinates of the complete row they differ near the right end. A family with a small part on one side therefore
keeps this property when registers are inserted or sorted.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d] (η : Bond d)

theorem cutEnergy_herm {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {X : Joint α d (n+1)} (hX : Xᴴ = X) : (cutEnergy η α X)ᴴ = cutEnergy η α X := by
  rw [cutEnergy,conjTranspose_add,conjTranspose_siteHom,bondEnergy_herm,hX]

theorem gibbs_adjoint {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (β : ℝ) (F Z : Matrix ι ι ℂ) :
    ‖gibbs H β (Fᴴ*Z)‖ = ‖gibbs H β (Zᴴ*F)‖ := by
  have h₁ : Zᴴ*F = (Fᴴ*Z)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [h₁,← gibbs_star H _ β hH,RCLike.norm_conj]

/-- A change of the energy near an end of the chain preserves the orthogonality to an algebra that contains a neighbourhood of this end. -/
theorem end_change (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {lo hi : ℕ}, hi ≤ lo+m → ∀ {X X' : Joint α d (n+1)}, X ∈ box α d (n+1) lo hi → X' ∈ box α d (n+1) lo hi → ‖X‖ ≤ B → ‖X'‖ ≤ B → Xᴴ = X → X'ᴴ = X' →
      (∀ Z, thermalNorm (cutEnergy η α X') β Z ≤ c*thermalNorm (cutEnergy η α X) β Z) ∧
      ∀ {j a b : ℕ}, between (n+1) (lo-(j+1)) (hi+j+1) ⊆ between (n+1) a b → ∀ {Z : Joint α d (n+1)} {κ : ℝ},
        (∀ F ∈ box α d (n+1) a b, ‖gibbs (cutEnergy η α X) β (Fᴴ*Z)‖ ≤ κ*‖F‖) →
          ∀ F ∈ box α d (n+1) a b, ‖gibbs (cutEnergy η α X') β (Fᴴ*Z)‖ ≤ c*(κ+(1/q)^j*‖Z‖)*‖F‖ := by
  obtain ⟨c,hc,h⟩ := ratio_compare η β B (m+1) 2 hq
  refine ⟨c^2,one_le_pow₀ hc,fun {n α} _ _ _ {lo hi} hm {X X'} hX hX' hn hn' hh hh' => ?_⟩
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hcc : c ≤ c^2 := by nlinarith
  have hg := interval_growth (n:=n) lo hi
  have hr : (bondsNear n lo hi 0).card ≤ m+1 := (bondsNear_card _ _).trans (by omega)
  have k₁ := h hg hr hX' hX hn' hn hh' hh
  have k₂ := h hg hr hX hX' hn hn' hh hh'
  refine ⟨fun Z => (k₁.1 Z).trans (mul_le_mul_of_nonneg_right hcc (thermalNorm_nonneg _ _ _)),fun {j a b} hab {Z κ} hZ F hF => ?_⟩
  let H := cutEnergy η α X
  let H' := cutEnergy η α X'
  let D := layerRatio η univ (bondsNear n lo hi) β X' X j
  have hHh : Hᴴ = H := cutEnergy_herm η hh
  have hHh' : H'ᴴ = H' := cutEnergy_herm η hh'
  have hD : D ∈ box α d (n+1) a b := (layerRatio_sites η univ β hX' hX j).mono ((region_between _ _ _).trans hab)
  have hq₀ : 0 ≤ (1/q)^j := by positivity
  have h₁ := gibbs_shift (H:=H') (K:=H) (β:=β) hHh' (Zᴴ*F)
  have hp : partition H β ≠ 0 := partition_ne_zero H β hHh
  have hp' : partition H' β ≠ 0 := partition_ne_zero H' β hHh'
  have h₂ : gibbs H' β (Zᴴ*F) = partition H β/partition H' β*gibbs H β (Zᴴ*F*shift H' H β) := by
    rw [h₁,← mul_assoc,div_mul_div_cancel₀ hp',div_self hp,one_mul]
  have h₃ : Zᴴ*F*shift H' H β = Zᴴ*(F*D)+Zᴴ*F*(shift H' H β-D) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc]
    abel
  have h₄ : ‖gibbs H β (Zᴴ*(F*D))‖ ≤ κ*(c*‖F‖) := by
    have k₃ := hZ (F*D) (OnSites.mul hF hD)
    rw [gibbs_adjoint hHh] at k₃
    rcases eq_or_ne F 0 with rfl | hF0
    · rw [Matrix.zero_mul,Matrix.mul_zero]
      simp [gibbs]
    have hκ : 0 ≤ κ := by
      have := (norm_nonneg _).trans (hZ F hF)
      exact nonneg_of_mul_nonneg_left this (norm_pos_iff.mpr hF0)
    refine k₃.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (k₁.2.2 j).1 (norm_nonneg _)
  have h₅ : ‖gibbs H β (Zᴴ*F*(shift H' H β-D))‖ ≤ ‖Z‖*‖F‖*(c*(1/q)^j) := by
    refine (norm_gibbs_le H _ β hHh).trans ((norm_mul_le _ _).trans ?_)
    refine mul_le_mul ((norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose])) (k₁.2.2 j).2 (norm_nonneg _) (by positivity)
  have h₆ : gibbs H β (Zᴴ*(F*D)+Zᴴ*F*(shift H' H β-D)) = gibbs H β (Zᴴ*(F*D))+gibbs H β (Zᴴ*F*(shift H' H β-D)) := gibbs_add _ _ _ _
  change ‖gibbs H' β (Fᴴ*Z)‖ ≤ _
  rw [gibbs_adjoint hHh',h₂,norm_mul,h₃,h₆]
  refine (mul_le_mul k₂.2.1 ((norm_add_le _ _).trans (add_le_add h₄ h₅)) (norm_nonneg _) hc₀).trans_eq ?_
  ring

section Transport
variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The unitary matrix after which the operators on one side of a cut are the operators on the sites of this side. -/
def sideRow (T : Steps (Joint α d (n+1))) (b : Bool) : Joint α d (n+1) := if b then 1 else rowMatrix T 0 (n+1)

/-- The operators on the sites of one side of a cut. -/
def sideBox (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) (b : Bool) (c : ℕ) : Submodule ℂ (Joint α d (n+1)) := if b then box α d (n+1) 0 c else box α d (n+1) c (n+1)

/-- The operators on the first sites or on the last sites. -/
def endBox (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) (b : Bool) (m : ℕ) : Submodule ℂ (Joint α d (n+1)) :=
  if b then box α d (n+1) 0 m else box α d (n+1) (n+1-m) (n+1)

omit [NeZero d] in
theorem turn_one {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : turnBy 1 X = X := by
  rw [turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

omit [NeZero d] in
theorem inSide_iff {T : Steps (Joint α d (n+1))} {b : Bool} {c : ℕ} {X : Joint α d (n+1)} : InSide T b c X ↔ turnBy (sideRow T b) X ∈ sideBox α d n b c := by
  cases b
  · exact Iff.rfl
  · change _ ↔ turnBy 1 X ∈ _
    rw [turn_one]
    exact Iff.rfl

omit [NeZero d] in
theorem sideRow_unit (T : Steps (Joint α d (n+1))) (b : Bool) : sideRow T b*(sideRow T b)ᴴ = 1 ∧ (sideRow T b)ᴴ*sideRow T b = 1 := by
  cases b
  · exact rowMatrix_unit (T:=T) 0 (n+1)
  · change (1 : Joint α d (n+1))*1ᴴ = 1 ∧ (1 : Joint α d (n+1))ᴴ*1 = 1
    rw [conjTranspose_one,Matrix.one_mul]
    exact ⟨rfl,rfl⟩

/-- An energy that differs from the energy of the chain by a bounded operator near the end of one side, after the unitary matrix of this side. -/
structure EndEnergy (T : Steps (Joint α d (n+1))) (b : Bool) (m : ℕ) (B τ : ℝ) (E X : Joint α d (n+1)) : Prop where
  herm : Eᴴ = E
  term : Xᴴ = X
  sites : X ∈ endBox α d n b m
  norm : ‖X‖ ≤ B
  near : ‖turnBy (sideRow T b) E-cutEnergy η α X‖ ≤ τ

omit [NeZero d] in
/-- A unitary matrix of the registers preserves the supports. -/
theorem turn_register {a b : ℕ} (S : Mat α) {X : Joint α d (n+1)} (hX : X ∈ box α d (n+1) a b) : turnBy (auxHom α (Cfg d (n+1)) S) X ∈ box α d (n+1) a b :=
  turn_box (OnSites.aux S) hX

omit [NeZero d] in
theorem turn_sideBox (S : Mat α) {b : Bool} {c : ℕ} {X : Joint α d (n+1)} (hX : X ∈ sideBox α d n b c) : turnBy (auxHom α (Cfg d (n+1)) S) X ∈ sideBox α d n b c := by
  cases b
  · exact turn_register S hX
  · exact turn_register S hX

/-- The change of the state when the list of registers changes. -/
theorem side_change (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T T' : Steps (Joint α d (n+1))} {b : Bool} {τ : ℝ} {E E' X X' : Joint α d (n+1)}, EndEnergy η T b m B τ E X → EndEnergy η T' b m B τ E' X' →
      ∀ {W : Joint α d (n+1)} {S : Mat α}, Wᴴ*W = 1 → W*Wᴴ = 1 → Sᴴ*S = 1 → S*Sᴴ = 1 → sideRow T' b*W = auxHom α (Cfg d (n+1)) S*sideRow T b →
        (∀ {σ : ℝ}, 0 ≤ σ → 8*(|β| * τ) ≤ σ^2 → ∀ Z, thermalNorm E' β (turnBy W Z) ≤ c*(thermalNorm E β Z+2*σ*‖Z‖)) ∧
        ∀ {j x : ℕ}, m+j+1 ≤ (if b then x else n+1-x) → ∀ {Z : Joint α d (n+1)} {κ : ℝ}, 0 ≤ κ →
          (∀ F, InSide T b x F → ‖gibbs E β (Fᴴ*Z)‖ ≤ κ*‖F‖) →
            ∀ F, InSide T' b x F → ‖gibbs E' β (Fᴴ*turnBy W Z)‖ ≤ c*(κ+(16*(|β| * τ)+(1/q)^j)*‖Z‖)*‖F‖ := by
  obtain ⟨c,hc,h⟩ := end_change η β B m hq
  refine ⟨c,hc,fun {n α} _ _ _ {T T' b τ E E' X X'} hE hE' {W S} hW hW' hS hS' hWS => ?_⟩
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  let R := sideRow T b
  let R' := sideRow T' b
  let A : Joint α d (n+1) := auxHom α (Cfg d (n+1)) S
  have hR : R*Rᴴ = 1 ∧ Rᴴ*R = 1 := sideRow_unit T b
  have hR' : R'*R'ᴴ = 1 ∧ R'ᴴ*R' = 1 := sideRow_unit T' b
  have hAh : Aᴴ = auxHom α (Cfg d (n+1)) Sᴴ := conjTranspose_auxHom S
  have hA : Aᴴ*A = 1 := by rw [hAh,← map_mul,hS,map_one]
  have hA' : A*Aᴴ = 1 := by rw [hAh,← map_mul,hS',map_one]
  have hRW : R*Wᴴ = Aᴴ*R' := by
    have h₁ : R'*W = A*R := hWS
    calc R*Wᴴ = Aᴴ*(A*R)*Wᴴ := by rw [← Matrix.mul_assoc,hA,Matrix.one_mul]
      _ = _ := by rw [← h₁,Matrix.mul_assoc,Matrix.mul_assoc,hW',Matrix.mul_one]
  let E₀ := turnBy Wᴴ E'
  let X₀ := turnBy Aᴴ X'
  have hE₀ : E₀ᴴ = E₀ := by rw [← turnBy_star,hE'.herm]
  have hX₀ : X₀ᴴ = X₀ := by rw [← turnBy_star,hE'.term]
  have hWh : Wᴴᴴ*Wᴴ = 1 := by rw [conjTranspose_conjTranspose,hW']
  have hAhh : Aᴴᴴ*Aᴴ = 1 := by rw [conjTranspose_conjTranspose,hA']
  have hXn : ‖X₀‖ ≤ B := (turnBy_norm hAhh X').trans hE'.norm
  have hnear : ‖turnBy R E₀-cutEnergy η α X₀‖ ≤ τ := by
    have h₁ : cutEnergy η α X₀ = turnBy Aᴴ (cutEnergy η α X') := by
      rw [cutEnergy,cutEnergy,turnBy_add]
      congr 1
      rw [hAh,turnBy,aux_site_comm,Matrix.mul_assoc,← hAh,conjTranspose_conjTranspose,hA,Matrix.mul_one]
    have h₂ : turnBy R E₀ = turnBy Aᴴ (turnBy R' E') := by rw [turnBy_comp,hRW,turnBy_comp]
    rw [h₁,h₂,← turnBy_sub]
    exact (turnBy_norm hAhh _).trans hE'.near
  have hKh := cutEnergy_herm η hE.term
  have hKh₀ := cutEnergy_herm η hX₀
  have hXs : X₀ ∈ endBox α d n b m := by
    change turnBy Aᴴ X' ∈ _
    rw [hAh]
    have := hE'.sites
    cases b
    · exact turn_register Sᴴ this
    · exact turn_register Sᴴ this
  have hlo : ∃ lo hi : ℕ, hi ≤ lo+m ∧ X ∈ box α d (n+1) lo hi ∧ X₀ ∈ box α d (n+1) lo hi ∧ ∀ {j x : ℕ}, m+j+1 ≤ (if b then x else n+1-x) →
      ∃ a a' : ℕ, sideBox α d n b x = box α d (n+1) a a' ∧ between (n+1) (lo-(j+1)) (hi+j+1) ⊆ between (n+1) a a' := by
    cases b
    · refine ⟨n+1-m,n+1,by omega,hE.sites,hXs,fun {j x} hx => ⟨x,n+1,rfl,fun i hi => ?_⟩⟩
      have := i.isLt
      simp only [Bool.false_eq_true,ite_false] at hx
      rw [mem_between] at hi ⊢
      omega
    · refine ⟨0,m,by omega,hE.sites,hXs,fun {j x} hx => ⟨0,x,rfl,fun i hi => ?_⟩⟩
      simp only [ite_true] at hx
      rw [mem_between] at hi ⊢
      omega
  obtain ⟨lo,hi,hlh,hXs₁,hXs₀,hside⟩ := hlo
  obtain ⟨h₁,h₂⟩ := h hlh hXs₁ hXs₀ hE.norm hXn hE.term hX₀
  have hback : turnBy W E₀ = E' := turnBy_restore hW' E'
  constructor
  · intro σ hσ hσ' Z
    have k₁ := (size_transport hE₀ hKh₀ hR.2 hR.1 hnear hσ hσ' Z).1
    have k₂ := (size_transport hE.herm hKh hR.2 hR.1 hE.near hσ hσ' Z).2
    have k₃ : thermalNorm E' β (turnBy W Z) = thermalNorm E₀ β Z := by rw [← hback,thermalNorm_turn hW]
    have k₄ : 0 ≤ σ*‖Z‖ := by positivity
    rw [k₃]
    calc _ ≤ c*(thermalNorm E β Z+σ*‖Z‖)+σ*‖Z‖ := k₁.trans (add_le_add ((h₁ _).trans (mul_le_mul_of_nonneg_left k₂ hc₀)) le_rfl)
      _ ≤ _ := by nlinarith
  · intro j x hx Z κ hκ hZ F hF
    obtain ⟨a,a',ha,hab⟩ := hside hx
    let u := |β| * τ
    have hu : 0 ≤ u := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hnear)
    have hz := norm_nonneg Z
    have hq₀ : 0 ≤ (1/q)^j := by positivity
    have k₁ : ∀ F ∈ box α d (n+1) a a', ‖gibbs (cutEnergy η α X) β (Fᴴ*turnBy R Z)‖ ≤ (κ+8*u*‖Z‖)*‖F‖ := by
      intro F hF
      let F₁ := turnBy Rᴴ F
      have l₀ : turnBy R F₁ = F := turnBy_restore hR.1 F
      have l₁ : InSide T b x F₁ := by
        rw [inSide_iff,ha]
        change turnBy R F₁ ∈ _
        rwa [l₀]
      have l₂ : ‖F₁‖ = ‖F‖ := by rw [← l₀,turnBy_norm_eq hR.2]
      have l₃ := gibbs_transport hE.herm hKh hR.2 hR.1 hE.near (β:=β) (F₁ᴴ*Z)
      rw [turnBy_mul hR.2,turnBy_star,l₀] at l₃
      have l₄ : ‖F₁ᴴ*Z‖ ≤ ‖F‖*‖Z‖ := (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose,l₂])
      have l₅ := hZ F₁ l₁
      rw [l₂] at l₅
      rw [← norm_neg,neg_sub] at l₃
      have l₆ := norm_le_norm_add_norm_sub' (gibbs (cutEnergy η α X) β (Fᴴ*turnBy R Z)) (gibbs E β (F₁ᴴ*Z))
      calc _ ≤ κ*‖F‖+8*u*(‖F‖*‖Z‖) := l₆.trans (add_le_add l₅ (l₃.trans (mul_le_mul_of_nonneg_left l₄ (by positivity))))
        _ = _ := by ring
    let F₀ := turnBy Wᴴ F
    have k₂ : turnBy R F₀ ∈ box α d (n+1) a a' := by
      rw [← ha,turnBy_comp,hRW,← turnBy_comp,hAh]
      exact turn_sideBox Sᴴ (inSide_iff.mp hF)
    have k₃ := h₂ hab k₁ _ k₂
    have k₄ : ‖turnBy R F₀‖ ≤ ‖F‖ := (turnBy_norm hR.2 _).trans (turnBy_norm hWh F)
    rw [turnBy_norm_eq hR.2 Z] at k₃
    have k₅ : gibbs E' β (Fᴴ*turnBy W Z) = gibbs E₀ β (F₀ᴴ*Z) := by
      rw [turnBy_gibbs hW β E₀,hback,turnBy_mul hW,turnBy_star,turnBy_restore hW']
    have k₆ := gibbs_transport hE₀ hKh₀ hR.2 hR.1 hnear (β:=β) (F₀ᴴ*Z)
    rw [turnBy_mul hR.2,turnBy_star] at k₆
    have k₇ : ‖F₀ᴴ*Z‖ ≤ ‖F‖*‖Z‖ := (norm_mul_le _ _).trans (by
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (turnBy_norm hWh F) hz)
    have k₈ := norm_le_norm_add_norm_sub' (gibbs E₀ β (F₀ᴴ*Z)) (gibbs (cutEnergy η α X₀) β ((turnBy R F₀)ᴴ*turnBy R Z))
    rw [k₅]
    have hf := norm_nonneg F
    calc _ ≤ c*(κ+8*u*‖Z‖+(1/q)^j*‖Z‖)*‖F‖+8*u*(‖F‖*‖Z‖) :=
          k₈.trans (add_le_add (k₃.trans (mul_le_mul_of_nonneg_left k₄ (by positivity))) (k₆.trans (mul_le_mul_of_nonneg_left k₇ (by positivity))))
      _ ≤ c*(κ+8*u*‖Z‖+(1/q)^j*‖Z‖)*‖F‖+c*(8*u*(‖F‖*‖Z‖)) := by
          have : 0 ≤ 8*u*(‖F‖*‖Z‖) := by positivity
          nlinarith
      _ = _ := by ring

end Transport

section Family
variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [NeZero d] in
theorem inSide_turn {T T' : Steps (Joint α d (n+1))} {b : Bool} {W : Joint α d (n+1)} {S : Mat α} (hWS : sideRow T' b*W = auxHom α (Cfg d (n+1)) S*sideRow T b)
    {c : ℕ} {Q : Joint α d (n+1)} (hQ : InSide T b c Q) : InSide T' b c (turnBy W Q) := by
  rw [inSide_iff,turnBy_comp,hWS,← turnBy_comp]
  exact turn_sideBox S (inSide_iff.mp hQ)

/-- A family with a small part on one side keeps this property when the list of registers changes. -/
theorem SmallPart.change (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T T' : Steps (Joint α d (n+1))} {b : Bool} {τ : ℝ} {E E' X X' : Joint α d (n+1)}, EndEnergy η T b m B τ E X → EndEnergy η T' b m B τ E' X' →
      ∀ {W : Joint α d (n+1)} {S : Mat α}, Wᴴ*W = 1 → W*Wᴴ = 1 → Sᴴ*S = 1 → S*Sᴴ = 1 → sideRow T' b*W = auxHom α (Cfg d (n+1)) S*sideRow T b →
        ∀ {N : ℕ} {pos : Fin N → ℕ} {g j : ℕ} {P κ ω σ : ℝ} {Y Q : Fin N → Joint α d (n+1)}, 0 ≤ κ → 0 ≤ σ → 8*(|β| * τ) ≤ σ^2 →
          (∀ x, m+j+1 ≤ (if b then pos x else n+1-pos x)) → (∀ x, ‖Y x‖ ≤ P) → SmallPart T E β b pos g P κ ω Y Q →
            SmallPart T' E' β b pos g P (c*(κ+(16*(|β| * τ)+(1/q)^j)*(2*P))) (c*(ω+2*σ*(Real.sqrt N*P))) (fun x => turnBy W (Y x)) fun x => turnBy W (Q x) := by
  obtain ⟨c,hc,h⟩ := side_change η β B m hq
  refine ⟨c,hc,fun {n α} _ _ _ {T T' b τ E E' X X'} hE hE' {W S} hW hW' hS hS' hWS {N pos g j P κ ω σ Y Q} hκ hσ hσ' hj hY hQ => ?_⟩
  obtain ⟨h₁,h₂⟩ := h hE hE' hW hW' hS hS' hWS
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hτ : 0 ≤ |β| * τ := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hE.near)
  have hq₀ : 0 ≤ (1/q)^j := by positivity
  refine ⟨fun x => (turnBy_norm hW _).trans (hQ.bound x),fun x => inSide_turn hWS (hQ.inside x),fun x F hF => ?_,fun x => ?_,fun a ha => ?_⟩
  · have k₁ := h₂ (hj x) hκ (hQ.orthogonal x) F hF
    rw [turnBy_sub] at k₁
    refine k₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) hc₀) (norm_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith [hY x,hQ.bound x])
  · have hP : 0 ≤ P := (norm_nonneg _).trans (hY x)
    have hN : 1 ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h₀ => by subst h₀; exact x.elim0
    refine (h₁ hσ hσ' _).trans (mul_le_mul_of_nonneg_left (add_le_add (hQ.size x) ?_) hc₀)
    refine mul_le_mul_of_nonneg_left ((hQ.bound x).trans ?_) (by positivity)
    exact le_mul_of_one_le_left hP hN
  · have k₁ : ∑ x, a x•turnBy W (Q x) = turnBy W (∑ x, a x•Q x) := by
      rw [turnBy,Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [turnBy,Matrix.mul_smul,Matrix.smul_mul]
    have k₂ : ‖∑ x, a x•Q x‖ ≤ N*P := by
      refine (norm_sum_le_of_le (n:=fun _ => P) _ fun x _ => ?_).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
      rw [norm_smul]
      have := hQ.bound x
      have h₀ := norm_nonneg (Q x)
      nlinarith [ha x]
    rw [k₁]
    refine (h₁ hσ hσ' _).trans ((mul_le_mul_of_nonneg_left (add_le_add (hQ.waves a ha) (mul_le_mul_of_nonneg_left k₂ (by positivity))) hc₀).trans_eq ?_)
    have h₃ := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) N)
    calc _ = c*(ω*Real.sqrt N+2*σ*((Real.sqrt N*Real.sqrt N)*P)) := by rw [h₃]
      _ = _ := by ring

omit [NeZero d] in
theorem SmallPart.mono {T : Steps (Joint α d (n+1))} {b : Bool} {E : Joint α d (n+1)} {β : ℝ} {N : ℕ} {pos : Fin N → ℕ} {g g' : ℕ} {P P' κ κ' ω ω' : ℝ} {Y Q : Fin N → Joint α d (n+1)}
    (h : SmallPart T E β b pos g P κ ω Y Q) (hg : g ≤ g') (hP : P ≤ P') (hκ : κ ≤ κ') (hω : ω ≤ ω') : SmallPart T E β b pos g' P' κ' ω' Y Q :=
  ⟨fun x => (h.bound x).trans hP,fun x => (h.inside x).wider hg,fun x F hF => (h.orthogonal x F hF).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _)),
    fun x => (h.size x).trans hω,h.waves.mono hω⟩

/-- A small change of the operators does not change the small part. -/
theorem SmallPart.near {T : Steps (Joint α d (n+1))} [Nonempty α] {b : Bool} {E : Joint α d (n+1)} {β : ℝ} (hE : Eᴴ = E) {N : ℕ} {pos : Fin N → ℕ} {g : ℕ} {P κ κ' ω : ℝ} {Y Y' Q : Fin N → Joint α d (n+1)}
    (h : SmallPart T E β b pos g P κ ω Y Q) (hY : ∀ x, ‖Y' x-Y x‖ ≤ κ') : SmallPart T E β b pos g P (κ+κ') ω Y' Q :=
  ⟨h.bound,h.inside,fun x F hF => by
    have h₁ : Fᴴ*(Y' x-Q x) = Fᴴ*(Y x-Q x)+Fᴴ*(Y' x-Y x) := by
      rw [← Matrix.mul_add]
      congr 1
      abel
    rw [h₁,gibbs_add]
    refine (norm_add_le _ _).trans ((add_le_add (h.orthogonal x F hF) ((norm_gibbs_le E _ β hE).trans ((norm_mul_le _ _).trans ?_))).trans_eq (add_mul κ κ' ‖F‖).symm)
    rw [l2_opNorm_conjTranspose,mul_comm]
    exact mul_le_mul_of_nonneg_right (hY x) (norm_nonneg _),h.size,h.waves⟩

/-- An average of families with small parts has a small part. -/
theorem SmallPart.average {T : Steps (Joint α d (n+1))} [Nonempty α] {b : Bool} {E : Joint α d (n+1)} {β : ℝ} (hE : Eᴴ = E) {N : ℕ} {pos : Fin N → ℕ} {g : ℕ} {P κ ω : ℝ}
    {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) {Y Q : ι → Fin N → Joint α d (n+1)}
    (h : ∀ i, SmallPart T E β b pos g P κ ω (Y i) (Q i)) : SmallPart T E β b pos g P κ ω (fun x => ∑ i, (p i:ℂ)•Y i x) fun x => ∑ i, (p i:ℂ)•Q i x := by
  have h₀ {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) : ∑ i, p i*f i ≤ c := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)).trans_eq ?_
    rw [← sum_mul,hp',one_mul]
  have hpn (i : ι) : ‖(p i:ℂ)‖ = p i := by rw [Complex.norm_real,Real.norm_of_nonneg (hp i)]
  have h₁ (F : ι → Joint α d (n+1)) : ‖∑ i, (p i:ℂ)•F i‖ ≤ ∑ i, p i*‖F i‖ := norm_sum_le_of_le _ fun i _ => by rw [norm_smul,hpn]
  have h₂ (F : ι → Joint α d (n+1)) : thermalNorm E β (∑ i, (p i:ℂ)•F i) ≤ ∑ i, p i*thermalNorm E β (F i) := by
    refine (Waves.norm_sum _ hE _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [thermalNorm_smul _ _ _ hE,hpn]
  refine ⟨fun x => (h₁ _).trans (h₀ fun i => (h i).bound x),fun x => ?_,fun x F hF => ?_,fun x => (h₂ _).trans (h₀ fun i => (h i).size x),fun a ha => ?_⟩
  · rw [inSide_iff]
    have k₁ : turnBy (sideRow T b) (∑ i, (p i:ℂ)•Q i x) = ∑ i, (p i:ℂ)•turnBy (sideRow T b) (Q i x) := by
      rw [turnBy,Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [turnBy,Matrix.mul_smul,Matrix.smul_mul]
    rw [k₁]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (inSide_iff.mp ((h i).inside x))
  · have k₁ : Fᴴ*(∑ i, (p i:ℂ)•Y i x-∑ i, (p i:ℂ)•Q i x) = ∑ i, (p i:ℂ)•(Fᴴ*(Y i x-Q i x)) := by
      rw [← sum_sub_distrib,Matrix.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_sub,Matrix.mul_smul]
    rw [k₁,gibbs_sum]
    refine (norm_sum_le_of_le (n:=fun i => p i*(κ*‖F‖)) _ fun i _ => ?_).trans (h₀ fun i => le_rfl)
    rw [gibbs_smul,norm_mul,hpn]
    exact mul_le_mul_of_nonneg_left ((h i).orthogonal x F hF) (hp i)
  · have k₁ : ∑ x, a x•∑ i, (p i:ℂ)•Q i x = ∑ i, (p i:ℂ)•∑ x, a x•Q i x := by
      simp only [smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => smul_comm _ _ _
    rw [k₁]
    exact (h₂ _).trans (h₀ fun i => (h i).waves a ha)

end Family

end Kpz.ThermalCorrected
