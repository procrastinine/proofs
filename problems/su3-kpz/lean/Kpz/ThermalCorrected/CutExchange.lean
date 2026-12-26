import Kpz.ThermalCorrected.CutEnergy
import Kpz.ThermalCorrected.RowSystem

/-!
# Exchange of the past and the future at a cut of a chain

The abstract exchange of the past and the future is applied to a chain with
registers. The state of the chain is compared with the state of the reference energy, which contains no
bond near the cut. All the operators that appear in the comparison stay in a box around the
cut if the given operator is supported there.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n : ℕ}

section Box
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The operators on an interval of sites and on the registers. -/
def box (α : Type) [Fintype α] [DecidableEq α] (d n a b : ℕ) : Submodule ℂ (Joint α d n) where
  carrier := {X | OnSites (between n a b) X}
  add_mem' h h' := h.add h'
  zero_mem' := OnSites.zero
  smul_mem' c _ h := h.smul c

theorem mem_box {a b : ℕ} {X : Joint α d n} : X ∈ box α d n a b ↔ OnSites (between n a b) X := Iff.rfl

theorem box_mono {a b a' b' : ℕ} (h : a' ≤ a) (h' : b ≤ b') : box α d n a b ≤ box α d n a' b' :=
  fun _ hX => hX.mono (between_mono h h')

/-- A conditional expectation does not enlarge the support. -/
theorem box_mean [NeZero d] {a b : ℕ} {S : Finset (Fin n)} {Z : Obs d n} {t : ℝ} {X : Joint α d n} (h : X ∈ box α d n a b) :
    siteMean S Z t X ∈ box α d n a b := (siteMean_support h).mono inter_subset_right

/-- The same is true after a rotation inside the box. -/
theorem box_turn [NeZero d] {a b : ℕ} {S : Finset (Fin n)} {Z : Obs d n} {t : ℝ} {J X : Joint α d n} (hJ : J ∈ box α d n a b)
    (h : X ∈ box α d n a b) : Mean.turn J (siteMean S Z t) X ∈ box α d n a b := by
  rw [Mean.turn_apply]
  exact ((OnSites.star hJ).mul (box_mean ((OnSites.mul hJ h).mul (OnSites.star hJ)))).mul hJ

end Box

section Local
variable [NeZero d] (η : Bond d) {α : Type} [Fintype α] [DecidableEq α] {p q : ℕ} {β : ℝ} {V : Joint α d (n+1)}

theorem nearShift_box (h : OnSites (between (n+1) p q) V) (j : ℕ) :
    nearShift η α p q β V j ∈ box α d (n+1) (p-(j+2)) (q+(j+2)) := by
  refine (layerRatio_sites η univ β (A:=between (n+1) (p-1) (q+1)) (h.mono (between_mono (by omega) (by omega)))
    (near_sites η α p q) j).mono ((region_between _ _ _).trans (between_mono (by omega) (by omega)))

theorem nearShift_box' (h : OnSites (between (n+1) p q) V) (j : ℕ) :
    nearShift' η α p q β V j ∈ box α d (n+1) (p-(j+2)) (q+(j+2)) := by
  refine (layerRatio_sites η univ β (A:=between (n+1) (p-1) (q+1)) (near_sites η α p q)
    (h.mono (between_mono (by omega) (by omega))) j).mono ((region_between _ _ _).trans (between_mono (by omega) (by omega)))

end Local

theorem exchange_constants {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) : ∃ c₂ c : ℝ, 0 < c₂ ∧ c₁ ≤ c₂ ∧ c₂ = c₁*(1+4*c₀^2) ∧
    c₀ ≤ c ∧ 2*c₀^2 ≤ c ∧ c₂ ≤ c ∧ 12*c₀ ≤ c := by
  have k₁ : 0 < c₁*(1+4*c₀^2) := by positivity
  have k₂ : 0 < c₀^2 := by positivity
  exact ⟨c₁*(1+4*c₀^2),13*c₀+2*c₀^2+c₁*(1+4*c₀^2),k₁,le_mul_of_one_le_right h₁.le (by linarith),rfl,by linarith,by linarith,by linarith,
    by linarith⟩

/-- The constant in the comparison of two states can be increased. -/
theorem Close.mono {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} {β c c' : ℝ} (h : Close H K β c) (hc : c ≤ c') :
    Close H K β c' where
  herm := h.herm
  herm' := h.herm'
  one := h.one.trans hc
  up X := (h.up X).trans (mul_le_mul_of_nonneg_right hc (thermalNorm_nonneg _ _ _))
  down X := (h.down X).trans (mul_le_mul_of_nonneg_right hc (thermalNorm_nonneg _ _ _))
  left X := (h.left X).trans (mul_le_mul_of_nonneg_right hc (thermalNorm_nonneg _ _ _))
  right X := (h.right X).trans (mul_le_mul_of_nonneg_right hc (thermalNorm_nonneg _ _ _))
  size := h.size.trans hc
  partition := h.partition.trans hc

section Exchange
variable {k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)
  (η : Bond d) (p : Sensor S₁ S₂)

/-- The projections of a cut in a chain with a bond energy. -/
def cutSides (x : Frame W₁ W₂ W K h C) {o m : ℕ} (ho : o+(k+l) ≤ n+1) (hm : k+l ≤ m) {Q : Joint x.α d (n+1)}
    (hQ : EndTurn x p o m Q) (β : ℝ) : Sides x p (reference η x.α n o (o+m)) β :=
  chainSides x p ho β hm (outer_energy η o m) hQ

variable {W₁ W₂ W K h C p}

section Formulas
variable (x : Frame W₁ W₂ W K h C) {o m : ℕ} (ho : o+(k+l) ≤ n+1) (hm : k+l ≤ m) {Q : Joint x.α d (n+1)}
  (hQ : EndTurn x p o m Q) (β : ℝ)

theorem cutSides_past : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).past =
    siteMean (between (n+1) 0 (o+k)) (energyAfter η n (o+m)) β := rfl

theorem cutSides_future : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).future =
    Mean.turn (chainJoin x ho) (siteMean (between (n+1) (o+k) (n+1)) (energyBefore η n o) β) := rfl

theorem cutSides_far : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).far =
    Mean.turn (Q*chainTurn x ho) (siteMean (between (n+1) (o+(k+l)) (n+1)) (energyBefore η n o) β) := rfl

theorem cutSides_embed (X : PairM x.α (Cfg d k × Cfg d l)) : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).embed X = place x.α ho X := rfl

variable {a b : ℕ} (ha : a ≤ o) (hb : o+m ≤ b) {X : Joint x.α d (n+1)} (hX : X ∈ box x.α d (n+1) a b)
include hX

/-- The three projections of a cut keep the operators of a box around the window. -/
theorem past_box : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).past X ∈ box x.α d (n+1) a b := by
  rw [cutSides_past]
  exact box_mean hX

include ha hb
theorem future_box : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).future X ∈ box x.α d (n+1) a b := by
  rw [cutSides_future]
  exact box_turn ((chainJoin_sites x ho).mono (between_mono ha (by omega))) hX

theorem far_box : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).far X ∈ box x.α d (n+1) a b := by
  rw [cutSides_far]
  exact box_turn ((hQ.sites.mono (between_mono (by omega) hb)).mul ((chainTurn_sites x ho).mono (between_mono ha (by omega)))) hX

end Formulas

/-- The commutators with the rotor after the change of the state. -/
theorem turning_change (x : Frame W₁ W₂ W K h C) {o m : ℕ} (ho : o+(k+l) ≤ n+1) (hm : k+l ≤ m) {Q : Joint x.α d (n+1)}
    (hQ : EndTurn x p o m Q) {β c a v : ℝ} (hc : 0 ≤ c) {y G : Joint x.α d (n+1)}
    (hG : ∀ X, thermalNorm (reference η x.α n o (o+m)) β (X*G) ≤ c*thermalNorm (reference η x.α n o (o+m)) β X)
    (hv : ∀ i j, ‖imaginary (reference η x.α n o (o+m)) (β/2) ⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),G⁆‖ ≤ c*v)
    (ha : ∀ i j, thermalNorm (reference η x.α n o (o+m)) β ⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),y⁆ ≤ a) :
    (cutSides W₁ W₂ W K h C η p x ho hm hQ β).turning (y*G) ≤ 4*(c*(a+v*thermalNorm (reference η x.α n o (o+m)) β y)) := by
  have hH := (cutSides W₁ W₂ W K h C η p x ho hm hQ β).herm
  set H := reference η x.α n o (o+m)
  have h₁ (i j : Fin 2) : thermalNorm H β ⁅(place x.α ho (auxHom x.α (Cfg d k × Cfg d l) (x.G.at' 0 i j)) : Joint x.α d (n+1)),y*G⁆ ≤ c*(a+v*thermalNorm H β y) := by
    rw [place_aux]
    set F := auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j)
    have h₂ : ⁅F,y*G⁆ = ⁅F,y⁆*G+y*⁅F,G⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [h₂]
    refine (thermalNorm_add H β _ _ hH).trans ((add_le_add ((hG _).trans (mul_le_mul_of_nonneg_left (ha i j) hc))
      ((thermalNorm_right H β y _ hH).trans (mul_le_mul_of_nonneg_right (hv i j) (thermalNorm_nonneg _ _ _)))).trans_eq ?_)
    ring
  change ∑ i, ∑ j, thermalNorm H β ⁅(place x.α ho (auxHom x.α (Cfg d k × Cfg d l) (x.G.at' 0 i j)) : Joint x.α d (n+1)),y*G⁆ ≤ _
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h₁ i j).trans_eq ?_
  simp only [Fin.sum_univ_two]
  ring

/-- The energy of a chain with an additional term at a cut. -/
def cutEnergy (α : Type) [Fintype α] [DecidableEq α] (V : Joint α d (n+1)) : Joint α d (n+1) :=
  siteHom α _ (bondEnergy η (univ : Finset (Fin n)))+V

variable (W₁ W₂ W K h C p) in
/-- Exchange of the past and the future at one cut of a chain. The constants do not depend on the chain, on the cut or on the registers. -/
theorem chain_exchange (hC : 0 ≤ C) (hK : 0 ≤ K) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : Frame W₁ W₂ W K h C), c*Real.sqrt x.δ ≤ 1 → ∀ {n o : ℕ} (ho : o+(k+l) ≤ n+1) (hm : k+l ≤ m) {Q : Joint x.α d (n+1)}
      (hQ : EndTurn x p o m Q) {V : Joint x.α d (n+1)}, Vᴴ = V → OnSites (between (n+1) o (o+m)) V → ‖V‖ ≤ B →
      Close (reference η x.α n o (o+m)) (cutEnergy η x.α V) β c ∧
      ∀ (j r : ℕ) (b : Bool) {y Y : Joint x.α d (n+1)} {P ν z e a v μ κ w : ℝ}, y ∈ box x.α d (n+1) (o-r) (o+m+r) → ‖y‖ ≤ P → ‖Y‖ ≤ P →
        P*(c*(1/q)^j) ≤ ν → Remainder (cutEnergy η x.α V) β ((cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C b) κ w y Y → 0 ≤ κ →
        c*P*κ ≤ ν^2 → thermalNorm (cutEnergy η x.α V) β y ≤ μ →
        thermalNorm (reference η x.α n o (o+m)) β ((cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C (!b)
          (y*shift (cutEnergy η x.α V) (reference η x.α n o (o+m)) β)) ≤ e →
        (∀ i j, thermalNorm (cutEnergy η x.α V) β ⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),y⁆ ≤ a) →
        (∀ i j, ‖⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),V⁆‖ ≤ v) → 0 < z → z ≤ 1 → c*P*x.δ^h ≤ z*ν →
        ∃ y₁ y₂ t N : Joint x.α d (n+1),
          (cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C (!b) (y*shift (cutEnergy η x.α V) (reference η x.α n o (o+m)) β)*
              shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β =
            y₁*shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β+y₂*shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β+t+N+Y ∧
          (cutSides W₁ W₂ W K h C η p x ho hm hQ β).far y₁ = 0 ∧ (cutSides W₁ W₂ W K h C η p x ho hm hQ β).past y₂ = 0 ∧
          ‖y₁‖ ≤ c*P/z ∧ ‖y₂‖ ≤ c*P/z ∧
          y₁ ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) ∧ y₂ ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) ∧
          thermalNorm (cutEnergy η x.α V) β (y₁*shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β) ≤ c*(w+e+a+(x.δ+v)*μ+ν) ∧
          thermalNorm (cutEnergy η x.α V) β (y₂*shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β) ≤ c*(w+e+a+(x.δ+v)*μ+ν) ∧
          thermalNorm (cutEnergy η x.α V) β t ≤ c*(Real.sqrt z*(w+e+a+(x.δ+v)*μ+ν)+ν) ∧
          thermalNorm (cutEnergy η x.α V) β N ≤ c*(w+ν) ∧
          (∀ F, (cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C b F = F → ‖gibbs (cutEnergy η x.α V) β (Fᴴ*N)‖ ≤ κ*‖F‖) ∧
          N = (cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C b (y*shift (cutEnergy η x.α V) (reference η x.α n o (o+m)) β)*
            shift (reference η x.α n o (o+m)) (cutEnergy η x.α V) β-Y := by
  obtain ⟨c₀,hc₀,h₀⟩ := cut_close η β B m hq
  obtain ⟨c₁,hc₁,h₁⟩ := exchange W₁ W₂ W K h C p hC hK (zero_le_one.trans hc₀)
  have hp₀ : 0 < c₀ := zero_lt_one.trans_le hc₀
  obtain ⟨c₂,c,hc₂,hcc,ec₂,e₀,e₁,e₂,e₃⟩ := exchange_constants hp₀ hc₁
  refine ⟨c,hc₀.trans e₀,fun x hx {n o} ho hm {Q} hQ {V} hV hVs hVn => ?_⟩
  obtain ⟨hS,hG⟩ := h₀ (n:=n) (α:=x.α) (o:=o) hV hVs hVn
  refine ⟨hS.mono e₀,fun j r b {y Y P ν z e a v μ κ w} hyb hy hY hτ hR hκ hκν hμ he ha hv hz hz₁ hs => ?_⟩
  obtain ⟨g₁,-,g₂,-,g₃,g₄⟩ := hG j
  have hP : 0 ≤ P := (norm_nonneg y).trans hy
  have hc : 0 ≤ c := hp₀.le.trans e₀
  have hq₀ : 0 ≤ (1/q)^j := by positivity
  have hν : 0 ≤ ν := (by positivity : 0 ≤ P*(c*(1/q)^j)).trans hτ
  have hμ₀ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hμ
  have he₀ : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans he
  have ha₀ : 0 ≤ a := (thermalNorm_nonneg _ _ _).trans (ha 0 0)
  have hv₀ : 0 ≤ v := (norm_nonneg _).trans (hv 0 0)
  have hw₀ : 0 ≤ w := (thermalNorm_nonneg _ _ _).trans hR.size
  have hδ := x.pos
  have hx₁ : c₁*Real.sqrt x.δ ≤ 1 := (mul_le_mul_of_nonneg_right (hcc.trans e₂) (Real.sqrt_nonneg _)).trans hx
  have hτ' : P*(c₀*(1/q)^j) ≤ ν := le_trans (by gcongr) hτ
  have hκ' : c₀^2*(2*P)*κ ≤ ν^2 := by
    refine le_trans ?_ hκν
    calc c₀^2*(2*P)*κ = 2*c₀^2*(P*κ) := by ring
      _ ≤ c*(P*κ) := mul_le_mul_of_nonneg_right e₁ (mul_nonneg hP hκ)
      _ = _ := by ring
  have hs' : 2*(P*c₀)*x.δ^h ≤ z*ν := by
    refine le_trans ?_ hs
    have k₁ : 2*c₀ ≤ c := by linarith
    calc 2*(P*c₀)*x.δ^h = 2*c₀*(P*x.δ^h) := by ring
      _ ≤ c*(P*x.δ^h) := mul_le_mul_of_nonneg_right k₁ (by positivity)
      _ = _ := by ring
  have hT := turning_change η x ho hm hQ (β:=β) (c:=c₀) (a:=c₀*a) (v:=v) hp₀.le (y:=y) g₄
    (fun i i' => (g₃ _).trans (mul_le_mul_of_nonneg_left (hv i i') hp₀.le))
    (fun i i' => (hS.down _).trans (mul_le_mul_of_nonneg_left (ha i i') hp₀.le))
  have hT' : (cutSides W₁ W₂ W K h C η p x ho hm hQ β).turning (y*nearShift η x.α o (o+m) β V j) ≤ 4*c₀^2*(a+v*μ) := by
    refine hT.trans ?_
    have k₁ := mul_le_mul_of_nonneg_left ((hS.down y).trans (mul_le_mul_of_nonneg_left hμ hp₀.le)) hv₀
    calc 4*(c₀*(c₀*a+v*thermalNorm (reference η x.α n o (o+m)) β y)) ≤ 4*(c₀*(c₀*a+v*(c₀*μ))) := by gcongr
      _ = _ := by ring
  obtain ⟨y₁,y₂,t,N,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀,f₁₂,f₁₁⟩ := h₁ x hx₁ (cutSides W₁ W₂ W K h C η p x ho hm hQ β) hS b hy hY g₁ g₂ hτ' hR hκ hκ'
    hμ he hT' hz hs'
  let u := w+e+a+(x.δ+v)*μ+ν
  have hu : 0 ≤ u := by positivity
  have hb : c₁*(w+e+4*c₀^2*(a+v*μ)+x.δ*μ+ν) ≤ c₂*u := by
    have k₁ : w+e+4*c₀^2*(a+v*μ)+x.δ*μ+ν ≤ (1+4*c₀^2)*u := by
      have k₂ : 0 ≤ 4*c₀^2*(w+e+x.δ*μ+ν)+(a+v*μ) := by positivity
      simp only [u]
      linarith
    calc _ ≤ c₁*((1+4*c₀^2)*u) := mul_le_mul_of_nonneg_left k₁ hc₁.le
      _ = _ := by rw [ec₂]; ring
  have hb' := hb.trans (mul_le_mul_of_nonneg_right e₂ hu)
  have hbox : y*nearShift η x.α o (o+m) β V j ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) :=
    OnSites.mul (box_mono (by omega) (by omega) hyb) (box_mono (by omega) (by omega) (nearShift_box η hVs j))
  obtain ⟨i₁,i₂⟩ := f₁₁ (box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)))
    (fun X hX => past_box η x ho hm hQ β hX)
    (fun X hX => future_box η x ho hm hQ β (by omega) (by omega) hX)
    (fun X hX => far_box η x ho hm hQ β (by omega) (by omega) hX) hbox
  refine ⟨y₁,y₂,t,N,f₁,f₂,f₃,f₄.trans ?_,f₅.trans ?_,i₁,i₂,f₆.trans hb',f₇.trans hb',f₈.trans ?_,f₉.trans ?_,f₁₀,f₁₂⟩
  · refine div_le_div_of_nonneg_right ?_ hz.le
    calc 4*(P*c₀) = 4*c₀*P := by ring
      _ ≤ c*P := mul_le_mul_of_nonneg_right (by linarith) hP
  · have k₁ : 4*(P*c₀) ≤ 4*(P*c₀)/z := by
      rw [le_div_iff₀ hz]
      exact mul_le_of_le_one_right (by positivity) hz₁
    calc 4*(P*c₀)+8*(P*c₀)/z ≤ 4*(P*c₀)/z+8*(P*c₀)/z := by linarith
      _ = 12*c₀*P/z := by ring
      _ ≤ c*P/z := by gcongr
  · have k₁ := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg z)
    have k₂ : c₁*ν ≤ c₂*ν := mul_le_mul_of_nonneg_right hcc hν
    calc c₁*(Real.sqrt z*(w+e+4*c₀^2*(a+v*μ)+x.δ*μ+ν)+ν) ≤ c₂*(Real.sqrt z*u+ν) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right e₂ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hu) hν)
  · exact mul_le_mul_of_nonneg_right (hcc.trans e₂) (add_nonneg hw₀ hν)

end Exchange
end Kpz.ThermalCorrected
