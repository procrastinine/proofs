import Kpz.ThermalCorrected.MeanFlow
import Kpz.ThermalCorrected.CutEnergy
import Kpz.ThermalCorrected.EndChange
import Kpz.ThermalRegister.CutImagKubo

/-!
# Locality and orthogonality of averaged operators

An operator on two sites is averaged over imaginary time. If the energy is changed far from the two sites, then the average changes by
an exponentially small amount. The averaged current of a conserved charge is orthogonal in the thermal state to all operators that commute with the charge on one
side.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d]

/-- The bonds within a distance of two neighbouring sites. -/
def around (n x R : ℕ) : Finset (Fin n) := bondsNear n x (x+2) R

theorem around_card (n x R : ℕ) : (around n x R).card ≤ 2*R+3 := by
  have h₁ := (interval_growth (n:=n) x (x+2)).size R
  have h₂ := bondsNear_card (n:=n) x (x+2)
  unfold around
  omega

theorem around_sites (η : Bond d) (α : Type) [Fintype α] [DecidableEq α] (n x R : ℕ) :
    OnSites (between (n+1) (x-(R+1)) (x+2+R+1)) (siteHom α (Cfg d (n+1)) (bondEnergy η (around n x R))) := by
  refine bonds_sites η fun b hb => ?_
  have h₁ := mem_bondsNear.mp hb
  rw [mem_between,mem_between]
  simp only [Fin.val_castSucc,Fin.val_succ]
  omega

/-- The evolution of an operator on two sites with the bonds near them. -/
theorem imaginary_around (η : Bond d) (β : ℝ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n x : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {X : Joint α d (n+1)}, OnSites (between (n+1) x (x+2)) X → ∀ t : ℝ, |t| ≤ |β| → ∀ (R : ℕ) (S : Finset (Fin n)), around n x R ⊆ S →
      ‖imaginary (siteHom α _ (bondEnergy η S)) t X-imaginary (siteHom α _ (bondEnergy η (around n x R))) t X‖ ≤ C*‖X‖*(1/q)^R ∧
      ‖imaginary (siteHom α _ (bondEnergy η S)) t X‖ ≤ C*‖X‖ ∧
      OnSites (between (n+1) (x-(R+1)) (x+2+R+1)) (imaginary (siteHom α _ (bondEnergy η (around n x R))) t X) := by
  let K := 2*(|β| * ((2:ℕ)*‖η.h‖))
  let C₀ := Real.exp (2*(|β| * (3*‖η.h‖))+q*K*Real.exp K)
  let C₁ := Real.exp (2*|β| * ‖η.h‖*(3:ℕ))*Real.exp (2*(2*(|β| * ((2:ℕ)*‖η.h‖)))*Real.exp (2*(|β| * ((2:ℕ)*‖η.h‖))))
  refine ⟨C₀+2*C₁,by positivity,fun {n x α} _ _ _ {X} hX t ht R S hS => ?_⟩
  have hU := interval_growth (n:=n) x (x+2)
  have hc : (bondsNear n x (x+2) 0).card ≤ 3 := (bondsNear_card (n:=n) x (x+2)).trans (by omega)
  have hx := norm_nonneg X
  have hp : 0 < q := by linarith
  refine ⟨?_,?_,?_⟩
  · obtain ⟨N,hN⟩ := hU.full
    have L := hU.layers η S t hX
    have h₁ := L.scaled_tail hq (Nat.le_add_right R N)
    have hF : bondsNear n x (x+2) (R+N) = univ := by
      refine eq_univ_of_forall fun b => hU.mono (Nat.le_add_left N R) ?_
      rw [hN]
      exact mem_univ b
    rw [hF,inter_univ,show S ∩ bondsNear n x (x+2) R = around n x R from inter_eq_right.mpr hS,imaginary_scale,imaginary_scale] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h₂ : 2*‖t•siteHom α (Cfg d (n+1)) (bondEnergy η (S ∩ bondsNear n x (x+2) 0))‖ ≤ 2*(|β| * (3*‖η.h‖)) := by
      rw [norm_smul,Real.norm_eq_abs]
      have k₁ := (norm_siteHom α (bondEnergy η (S ∩ bondsNear n x (x+2) 0))).trans (bondEnergy_norm η _)
      have k₂ : ((S ∩ bondsNear n x (x+2) 0).card:ℝ) ≤ 3 := by exact_mod_cast (card_le_card inter_subset_right).trans hc
      gcongr
      exact k₁.trans (by gcongr)
    have h₃ : 2*(|t| * ((2:ℕ)*‖η.h‖)) ≤ K := by simp only [K]; gcongr
    have h₄ : Real.exp (2*‖t•siteHom α (Cfg d (n+1)) (bondEnergy η (S ∩ bondsNear n x (x+2) 0))‖+
        q*(2*(|t| * ((2:ℕ)*‖η.h‖)))*Real.exp (2*(|t| * ((2:ℕ)*‖η.h‖)))) ≤ C₀ := by
      refine Real.exp_le_exp.mpr (add_le_add h₂ ?_)
      gcongr
    have h₅ : 0 ≤ C₁ := by positivity
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h₄.trans (by linarith)) hx
  · have h₁ := hU.imaginary_norm η S t hX hc
    refine h₁.trans ?_
    have h₂ : Real.exp (2*|t| * ‖η.h‖*(3:ℕ))*Real.exp (2*(2*(|t| * ((2:ℕ)*‖η.h‖)))*Real.exp (2*(|t| * ((2:ℕ)*‖η.h‖)))) ≤ C₁ := by
      simp only [C₁]
      gcongr
    have h₃ : 0 ≤ C₀ := by positivity
    calc _ ≤ 2*(‖X‖*C₁) := by gcongr
      _ ≤ _ := by nlinarith
  · have h₁ := around_sites η α n x R
    have h₂ (s : ℝ) : OnSites (between (n+1) (x-(R+1)) (x+2+R+1)) (ThermalState.weight (siteHom α (Cfg d (n+1)) (bondEnergy η (around n x R))) s) :=
      fun i hi a b => (commute_weight _ _ (h₁ i hi a b)).eq
    refine ((h₂ (-t)).mul (hX.mono fun i hi => ?_)).mul (h₂ t)
    rw [mem_between] at hi ⊢
    omega

/-- A physical operator on a set of sites commutes with the matrix units of the other sites. -/
theorem physical_iff {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Finset (Fin n)} {X : Obs d n} :
    OnSites A (siteHom α _ X) ↔ ∀ j ∉ A, (siteMU j).Comm X := by
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun a => forall_congr' fun b => ?_
  rw [SU_E,← map_mul,← map_mul]
  exact (siteHom_injective (α:=α)).eq_iff

/-- An interaction on sites far from two sites does not change the evolution of an operator on them, up to an exponentially small error. -/
theorem imaginary_far (η : Bond d) (β B : ℝ) (r₀ M : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n x : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)}
    {F : Finset (Fin (n+1))} {V : Joint α d (n+1)} {X₀ : Obs d (n+1)}, Growth U F M → (U 0).card ≤ r₀ → OnSites F V → ‖V‖ ≤ B → OnSites (between (n+1) x (x+2)) (siteHom α _ X₀) →
      ∀ t : ℝ, |t| ≤ |β| → ∀ R : ℕ, (∀ j ∈ Growth.region U F R, j ∉ between (n+1) (x-(R+1)) (x+2+R+1)) →
        ‖imaginary (cutEnergy η α V) t (siteHom α _ X₀)-imaginary (siteHom α _ (bondEnergy η (around n x R))) t (siteHom α _ X₀)‖ ≤ C*‖siteHom α (Cfg d (n+1)) X₀‖*(1/q)^R := by
  obtain ⟨C₁,hC₁,h₁⟩ := imaginary_around η β hq
  obtain ⟨C₂,hC₂,h₂⟩ := ratio_uniform η β (max B 0) r₀ M (by linarith : 1 < q)
  refine ⟨2*C₂*C₁*(2*C₂)*2+2*C₂*C₁*(2*C₂),by positivity,fun {n x α} _ _ _ {U F V X₀} hU hc hV hB hX t ht R hR => ?_⟩
  let X : Joint α d (n+1) := siteHom α _ X₀
  have ht' : |-t| ≤ |β| := by rwa [abs_neg]
  have h0 : |(0:ℝ)| ≤ |β| := by rw [abs_zero]; exact abs_nonneg β
  have hO : OnSites F (0 : Joint α d (n+1)) := OnSites.zero
  have hB' := hB.trans (le_max_left B 0)
  have hO' : ‖(0 : Joint α d (n+1))‖ ≤ max B 0 := norm_zero.trans_le (le_max_right B 0)
  have hp : (0:ℝ) < 1/q := by positivity
  have hp₁ : 1/q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  let r := energyRatio η univ (-t) V (0 : Joint α d (n+1))
  let s := energyRatio η univ (-t) (0 : Joint α d (n+1)) V
  let r' := layerRatio η univ U (-t) V (0 : Joint α d (n+1)) R
  let A := imaginary (siteHom α _ (bondEnergy η (around n x R))) t X
  let Z := imaginary (siteHom α _ (bondEnergy η univ)) t X
  have z (M : Joint α d (n+1)) : imaginary (siteHom α _ (bondEnergy η univ)) 0 M = M := by simp [imaginary]
  have hr := h₂ hU hc V 0 hV hO hB' hO' univ univ (-t) 0 ht' h0
  have hs := h₂ hU hc 0 V hO hV hO' hB' univ univ (-t) 0 ht' h0
  simp only [z] at hr hs
  have hrn : ‖r‖ ≤ 2*C₂ := by
    have k := norm_add_le (r-layerRatio η univ U (-t) V 0 0) (layerRatio η univ U (-t) V 0 0)
    rw [sub_add_cancel] at k
    have k' := (hr 0).2
    rw [pow_zero,mul_one] at k'
    linarith [(hr 0).1]
  have hsn : ‖s‖ ≤ 2*C₂ := by
    have k := norm_add_le (s-layerRatio η univ U (-t) 0 V 0) (layerRatio η univ U (-t) 0 V 0)
    rw [sub_add_cancel] at k
    have k' := (hs 0).2
    rw [pow_zero,mul_one] at k'
    linarith [(hs 0).1]
  have hrs : r*s = 1 := by
    simp only [r,s,energyRatio,neg_neg,add_zero]
    have k₁ := weight_mul_neg (siteHom α (Cfg d (n+1)) (bondEnergy η univ)) t
    have k₂ := weight_neg_mul (siteHom α (Cfg d (n+1)) (bondEnergy η univ)+V) t
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (ThermalState.weight _ t) (ThermalState.weight _ (-t)),k₁,Matrix.one_mul,k₂]
  have hZ : imaginary (cutEnergy η α V) t X = r*Z*s := by
    simp only [r,s,Z,energyRatio,neg_neg,add_zero,imaginary]
    have k₁ := weight_mul_neg (siteHom α (Cfg d (n+1)) (bondEnergy η univ)) t
    change ThermalState.weight (siteHom α _ (bondEnergy η univ)+V) (-t)*X*ThermalState.weight (siteHom α _ (bondEnergy η univ)+V) t = _
    set a := ThermalState.weight (siteHom α _ (bondEnergy η univ)+V) (-t)
    set b := ThermalState.weight (siteHom α _ (bondEnergy η univ)+V) t
    set u := ThermalState.weight (siteHom α (Cfg d (n+1)) (bondEnergy η univ)) t
    set v := ThermalState.weight (siteHom α (Cfg d (n+1)) (bondEnergy η univ)) (-t)
    calc _ = a*(u*v)*X*(u*v)*b := by rw [k₁,Matrix.mul_one,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hA := h₁ hX t ht R univ (subset_univ _)
  have hAn : ‖A‖ ≤ C₁*‖X‖ := (h₁ hX t ht R (around n x R) subset_rfl).2.1
  have hcom : Commute r' A := by
    have k₁ : A = siteHom α _ (imaginary (bondEnergy η (around n x R)) t X₀) := (imaginary_hom _ _ (siteHom α _) _).symm
    have k₂ := (h₁ hX t ht R (around n x R) subset_rfl).2.2
    have k₃ := layerRatio_sites (U:=U) η univ (-t) hV hO R
    change OnSites _ A at k₂
    rw [k₁,physical_iff] at k₂
    rw [k₁]
    exact k₃.commute_physical fun j hj => k₂ j (hR j hj)
  have he : imaginary (cutEnergy η α V) t X-A = r*(Z-A)*s+((r-r')*A-A*(r-r'))*s := by
    rw [hZ]
    have k₁ : (r-r')*A-A*(r-r') = r*A-A*r := by rw [Matrix.sub_mul,Matrix.mul_sub,hcom.eq]; abel
    rw [k₁,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc A r s,hrs,Matrix.mul_one]
    abel
  rw [he]
  have hx := norm_nonneg X
  have e₁ : ‖r*(Z-A)*s‖ ≤ 2*C₂*(C₁*‖X‖*(1/q)^R)*(2*C₂) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hrn hA.1 (norm_nonneg _) (by positivity))) hsn (norm_nonneg _) (by positivity))
  have e₂ : ‖((r-r')*A-A*(r-r'))*s‖ ≤ 2*(C₂*(1/q)^R)*(C₁*‖X‖)*(2*C₂) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_comm_le _ _).trans ?_) hsn (norm_nonneg _) (by positivity))
    have k₂ : ‖r-r'‖ ≤ C₂*(1/q)^R := (hr R).2
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add e₁ e₂).trans ?_)
  have k₃ : 0 ≤ C₂*C₁*C₂*‖X‖*(1/q)^R := by positivity
  nlinarith

/-- An interaction far from two sites does not change the evolution of an operator on them, up to an exponentially small error. -/
theorem imaginary_end (η : Bond d) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n x p : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {V : Joint α d (n+1)} {X₀ : Obs d (n+1)}, OnSites (between (n+1) p (p+m)) V → ‖V‖ ≤ B → OnSites (between (n+1) x (x+2)) (siteHom α _ X₀) → ∀ t : ℝ, |t| ≤ |β| → ∀ R : ℕ,
      p+m+2*R+2 ≤ x ∨ x+2*R+4 ≤ p →
      ‖imaginary (cutEnergy η α V) t (siteHom α _ X₀)-imaginary (siteHom α _ (bondEnergy η (around n x R))) t (siteHom α _ X₀)‖ ≤ C*‖siteHom α (Cfg d (n+1)) X₀‖*(1/q)^R := by
  obtain ⟨C,hC,h⟩ := imaginary_far η β B (m+1) 2 hq
  refine ⟨C,hC,fun {n x p α} _ _ _ {V X₀} hV hB hX t ht R hR => h (interval_growth p (p+m)) ((bondsNear_card p (p+m)).trans (by omega)) hV hB hX t ht R fun j hj => ?_⟩
  have k₄ := mem_between.mp (region_between p (p+m) R hj)
  rw [mem_between]
  omega

section Charge
variable {η : Bond d} {S : Cartesian (One d)} (hη : Isotropic η S) {n : ℕ}

include hη in
/-- A bond commutes with the spin of an interval that contains it or that does not meet it. -/
theorem bond_interval {x l r : ℕ} (hx : x+2 ≤ n) (hr : r ≤ n) (hl : l ≤ r) (h : (l ≤ x ∧ x+2 ≤ r) ∨ x+2 ≤ l ∨ r ≤ x) (a : Fin 3) :
    Commute (SpinMoment.spinOn S n l r a) (padL d 0 n x 2 η.h) := by
  have h₂ : Avoid (fun y : Fin n => y.val < x ∨ x+2 ≤ y.val) (padL d 0 n x 2 η.h) := fun y hy => pad_site_outside y (by omega) _
  have k₁ {l r : ℕ} (h : r ≤ x) : Commute (SpinMoment.spinOn S n l r a) (padL d 0 n x 2 η.h) :=
    commute_separate (p:=x) ((SpinMoment.spinOn_avoid l r a).mono fun _ h' => .inr (h.trans h')) (h₂.mono fun _ h => .inl h)
  have k₂ {l r : ℕ} (h : x+2 ≤ l) : Commute (SpinMoment.spinOn S n l r a) (padL d 0 n x 2 η.h) :=
    (commute_separate (p:=x+2) (h₂.mono fun _ h => .inr h) ((SpinMoment.spinOn_avoid l r a).mono fun _ h' => .inl (h'.trans_le h))).symm
  rcases h with h | h | h
  · have k₃ := bond_commute hη hx a
    rw [SpinMoment.spinOn_split (Nat.zero_le l) (hl.trans hr),SpinMoment.spinOn_split hl hr] at k₃
    have k₄ := (k₃.sub_left (k₁ (l:=0) h.1)).sub_left (k₂ (r:=n) h.2)
    rwa [add_sub_cancel_left,add_sub_cancel_right] at k₄
  · exact k₂ h
  · exact k₁ h

/-- The spin on one side of a cut. -/
def sideSpin (S : Cartesian (One d)) (n : ℕ) (b : Bool) (c : ℕ) : Cartesian (Obs d n) := if b then SpinMoment.spinOn S n c n else SpinMoment.spinOn S n 0 c

theorem spinDeriv_lie {ι : Type} [Fintype ι] [DecidableEq ι] (H Q : Mat ι) : spinDeriv H Q = Complex.I•⁅H,Q⁆ := rfl

include hη in
/-- The current through a cut is the derivative of the spin on either side. -/
theorem side_current {c : ℕ} (hc : c+2 ≤ n+1) (b : Bool) (a : Fin 3) :
    spinDeriv (bondEnergy η (univ : Finset (Fin n))) (sideSpin S (n+1) b (c+1) a) = (if b then (1:ℂ) else -1)•flow η S (n+1) c a := by
  have h₁ : ⁅bondEnergy η (univ : Finset (Fin n)),SpinMoment.spinOn S (n+1) (c+1) (n+1) a⁆ = ⁅padL d 0 (n+1) c 2 η.h,SpinMoment.spinOn S (n+1) (c+1) (c+2) a⁆ := by
    have k₀ : bondEnergy η (univ : Finset (Fin n)) = ∑ b : Fin n, padL d 0 (n+1) b.val 2 η.h := sum_congr rfl fun b _ => bond_pad η b
    rw [k₀,sum_lie,sum_eq_single (⟨c,by omega⟩ : Fin n)]
    · rw [SpinMoment.spinOn_split (S:=S) (n:=n+1) (l:=c+1) (k:=c+2) (a:=n+1) (Nat.le_succ _) hc,lie_add]
      have k₁ := (bond_interval hη hc le_rfl hc (.inr (.inl le_rfl)) a).symm.lie_eq
      rw [k₁,add_zero]
    · intro b _ hb
      refine (bond_interval hη (by have := b.isLt; omega) le_rfl (by omega) ?_ a).symm.lie_eq
      have k₁ : b.val ≠ c := fun h => hb (Fin.ext h)
      have := b.isLt
      omega
    · exact fun h => absurd (mem_univ _) h
  have h₂ : ⁅bondEnergy η (univ : Finset (Fin n)),SpinMoment.spinOn S (n+1) 0 (n+1) a⁆ = 0 := by
    have k₀ : bondEnergy η (univ : Finset (Fin n)) = ∑ b : Fin n, padL d 0 (n+1) b.val 2 η.h := sum_congr rfl fun b _ => bond_pad η b
    rw [k₀,sum_lie]
    refine sum_eq_zero fun b _ => ?_
    have := b.isLt
    exact (bond_interval hη (by omega) le_rfl (Nat.zero_le _) (.inl ⟨Nat.zero_le _,by omega⟩) a).symm.lie_eq
  rw [spinDeriv_lie]
  cases b
  · have k₁ : SpinMoment.spinOn S (n+1) 0 (c+1) a = SpinMoment.spinOn S (n+1) 0 (n+1) a-SpinMoment.spinOn S (n+1) (c+1) (n+1) a := by
      rw [SpinMoment.spinOn_split (S:=S) (Nat.zero_le (c+1)) (show c+1 ≤ n+1 by omega),add_sub_cancel_right]
    simp only [sideSpin,Bool.false_eq_true,ite_false]
    rw [k₁,lie_sub,h₂,h₁,zero_sub,smul_neg,flow_bracket hc,neg_smul,one_smul]
  · simp only [sideSpin,ite_true]
    rw [h₁,flow_bracket hc,one_smul]

include hη in
theorem side_current_pauli {c : ℕ} (hc : c+2 ≤ n+1) (b : Bool) (i k : Fin 2) :
    spinDeriv (bondEnergy η (univ : Finset (Fin n))) (Rotor.pauli (sideSpin S (n+1) b (c+1)) i k) = (if b then (1:ℂ) else -1)•Rotor.pauli (flow η S (n+1) c) i k := by
  let f : Obs d (n+1) →ₗ[ℂ] Obs d (n+1) := Complex.I•LieModule.toEnd ℂ (Obs d (n+1)) (Obs d (n+1)) (bondEnergy η (univ : Finset (Fin n)))
  have h₁ := pauli_map f (sideSpin S (n+1) b (c+1)) i k
  have h₂ : (fun a => f (sideSpin S (n+1) b (c+1) a)) = fun a => (if b then (1:ℂ) else -1)•flow η S (n+1) c a := funext fun a => side_current hη hc b a
  have h₃ := pauli_map ((if b then (1:ℂ) else -1)•(LinearMap.id : Obs d (n+1) →ₗ[ℂ] Obs d (n+1))) (flow η S (n+1) c) i k
  rw [h₂] at h₁
  exact h₁.trans h₃.symm

omit [NeZero d] in
theorem sideSpin_sites (b : Bool) (c : ℕ) (i k : Fin 2) {j : Fin n} (hj : if b then j.val < c else c ≤ j.val) : (siteMU j).Comm (Rotor.pauli (sideSpin S n b c) i k) := by
  have h (a : Fin 3) : (siteMU j).Comm (sideSpin S n b c a) := by
    cases b
    · exact SpinMoment.spinOn_avoid 0 c a j (.inr hj)
    · exact SpinMoment.spinOn_avoid c n a j (.inl hj)
  intro u v
  have h' (a : Fin 3) : Commute ((siteMU j).E u v) (sideSpin S n b c a) := (h a u v).symm
  have k₁ : Commute ((siteMU j).E u v) (Rotor.pauli (sideSpin S n b c) i k) := by
    fin_cases i <;> fin_cases k <;> simp only [Rotor.pauli]
    · exact h' 2
    · exact (h' 0).sub_right ((h' 1).smul_right _)
    · exact (h' 0).add_right ((h' 1).smul_right _)
    · exact (h' 2).neg_right
  exact k₁.symm.eq

theorem flow_sites {c : ℕ} (hc : c+2 ≤ n) (i k : Fin 2) (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    OnSites (between n c (c+2)) (siteHom α (Cfg d n) (Rotor.pauli (flow η S n c) i k)) := by
  rw [physical_iff]
  intro j hj
  have k₁ : Rotor.pauli (flow η S n c) i k = padL d 0 n c 2 (Rotor.pauli (fun a => η.jcur2 (S a)) i k) := (pauli_map (padL d 0 n c 2) _ i k).symm
  rw [k₁]
  rw [mem_between] at hj
  exact pad_site_outside j (by omega) _

/-- An averaged current is orthogonal to the operators on one side of its cut, up to an exponentially small error. -/
theorem flow_orthogonal (hη : Isotropic η S) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n c R : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] {b : Bool} {V G : Joint α d (n+1)}, Vᴴ = V → V ∈ endBox α d n b m → ‖V‖ ≤ B → G ∈ sideBox α d n b (c+1) → m+2*R+2 ≤ c → c+2*R+4+m ≤ n+1 → ∀ i k,
      ‖gibbs (cutEnergy η α V) β (G*siteHom α _ (Rotor.pauli (meanFlow η η S β (around n c R) c) i k))‖ ≤ C*(1/q)^R*‖G‖ := by
  obtain ⟨C,hC,h₁⟩ := imaginary_end η β B m hq
  have hf := flowSize_nonneg η S
  refine ⟨C*(flowSize η S+1),by positivity,fun {n c R α} _ _ _ {b V G} hV hs hB hG hc hn i k => ?_⟩
  let J : Joint α d (n+1) := siteHom α _ (Rotor.pauli (flow η S (n+1) c) i k)
  let Q : Joint α d (n+1) := siteHom α _ (Rotor.pauli (sideSpin S (n+1) b (c+1)) i k)
  let H := cutEnergy η α V
  have hH : Hᴴ = H := cutEnergy_herm η hV
  have hp : (0:ℝ) < 1/q := by positivity
  have hGQ : Commute G Q := by
    cases b
    · exact OnSites.commute_physical hG fun j hj => sideSpin_sites false (c+1) i k (mem_between.mp hj).1
    · exact OnSites.commute_physical hG fun j hj => sideSpin_sites true (c+1) i k (mem_between.mp hj).2
  have hVQ : Commute V Q := by
    cases b
    · exact OnSites.commute_physical hs fun j hj => sideSpin_sites false (c+1) i k (show c+1 ≤ j.val by have := (mem_between.mp hj).1; omega)
    · exact OnSites.commute_physical hs fun j hj => sideSpin_sites true (c+1) i k (show j.val < c+1 by have := (mem_between.mp hj).2; omega)
  have hd : spinDeriv H Q = (if b then (1:ℂ) else -1)•J := by
    have k₁ : spinDeriv H Q = siteHom α _ (spinDeriv (bondEnergy η univ) (Rotor.pauli (sideSpin S (n+1) b (c+1)) i k)) := by
      simp only [spinDeriv,H,Q,cutEnergy,map_smul,map_sub,map_mul,Matrix.add_mul,Matrix.mul_add]
      rw [hVQ.eq]
      congr 1
      abel
    rw [k₁,side_current_pauli hη (by omega) b i k,map_smul]
  have h₀ : gibbs H β (G*imagAverage H β J) = 0 := by
    have k₁ := Kpz.ThermalTransport.Auxiliary.imaginary_orthogonal H G Q β hGQ
    rw [hd,map_smul,Matrix.mul_smul,gibbs_smul] at k₁
    refine (mul_eq_zero.mp k₁).resolve_left ?_
    cases b <;> simp
  have hJ : ‖J‖ ≤ flowSize η S := (norm_siteHom α _).trans (flow_size η S (by omega) i k)
  have hdiff : ‖imagAverage H β J-siteHom α _ (Rotor.pauli (meanFlow η η S β (around n c R) c) i k)‖ ≤ C*‖J‖*(1/q)^R := by
    rw [meanFlow_site]
    refine imagAverage_difference _ _ β _ fun t ht => ?_
    have k₂ := flow_sites (η:=η) (S:=S) (by omega : c+2 ≤ n+1) i k α
    cases b
    · have k₁ : OnSites (between (n+1) (n+1-m) (n+1-m+m)) V := by rw [show n+1-m+m = n+1 by omega]; exact hs
      exact h₁ k₁ hB k₂ t ht R (.inr (by omega))
    · have k₁ : OnSites (between (n+1) 0 (0+m)) V := by rw [zero_add]; exact hs
      exact h₁ k₁ hB k₂ t ht R (.inl (by omega))
  have he : gibbs H β (G*siteHom α _ (Rotor.pauli (meanFlow η η S β (around n c R) c) i k)) =
      -gibbs H β (G*(imagAverage H β J-siteHom α _ (Rotor.pauli (meanFlow η η S β (around n c R) c) i k))) := by
    rw [Matrix.mul_sub,gibbs_sub,h₀,zero_sub,neg_neg]
  rw [he,norm_neg]
  refine (norm_gibbs_le H _ β hH).trans ((norm_mul_le _ _).trans ?_)
  calc _ ≤ ‖G‖*(C*(flowSize η S+1)*(1/q)^R) := by
        refine mul_le_mul_of_nonneg_left (hdiff.trans ?_) (norm_nonneg _)
        gcongr
        linarith
    _ = _ := by ring

end Charge

/-- The interaction ξ generates the physical current. The bond η sets
the equilibrium weights for the cut estimates. The only joint condition
is orthogonality to observables on the opposite side of the cut. -/
structure FlowPair (η ξ : Bond d) (S : Cartesian (One d)) : Prop where
  thermal : Isotropic η S
  physical : Isotropic ξ S
  orthogonal : ∀ (β B : ℝ) (m : ℕ) {q : ℝ} (_ : 2 ≤ q), ∃ C : ℝ, 0 < C ∧ ∀ {n c R : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] {b : Bool} {V G : Joint α d (n+1)}, Vᴴ = V → V ∈ endBox α d n b m → ‖V‖ ≤ B → G ∈ sideBox α d n b (c+1) → m+2*R+2 ≤ c → c+2*R+4+m ≤ n+1 → ∀ i k,
      ‖gibbs (cutEnergy η α V) β (G*siteHom α _ (Rotor.pauli (meanFlow η ξ S β (around n c R) c) i k))‖ ≤ C*(1/q)^R*‖G‖

theorem FlowPair.same {η : Bond d} {S : Cartesian (One d)}
    (h : Isotropic η S) : FlowPair η η S :=
  ⟨h,h,fun β B m _ hq => flow_orthogonal h β B m hq⟩

end Kpz.ThermalCorrected
