import Kpz.ThermalCorrected.CutPieces
import Kpz.ThermalCorrected.WaveFamily

/-!
# Exchange of the past and the future for sums over all cuts

A family of operators, one for each cut of a chain, is written as a part that is orthogonal to the
past (or to the future) of the cut and a second part. If all sums of the second parts with bounded coefficients have
a second moment of the order of the number of cuts, then the same is true for the decomposition with respect to
the other side.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

section Transport
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E K U : Matrix ι ι ℂ} {β τ : ℝ}

/-- Expectations in two states that are close after a rotation. -/
theorem gibbs_transport (hE : Eᴴ = E) (hK : Kᴴ = K) (h : Uᴴ*U = 1) (h' : U*Uᴴ = 1) (hn : ‖turnBy U E-K‖ ≤ τ) (X : Matrix ι ι ℂ) :
    ‖gibbs E β X-gibbs K β (turnBy U X)‖ ≤ 8*(|β| * τ)*‖X‖ := by
  have h₁ := gibbs_stability hK (by rw [← turnBy_star,hE]) β (turnBy U X) (K:=turnBy U E)
  rw [← turnBy_gibbs h] at h₁
  refine h₁.trans ?_
  have h₂ := (turnBy_norm_eq h X).le
  rw [← norm_neg,neg_sub] at hn
  have h₃ : 0 ≤ τ := (norm_nonneg _).trans hn
  gcongr

/-- The size of an operator in two states that are close after a rotation. -/
theorem size_transport (hE : Eᴴ = E) (hK : Kᴴ = K) (h : Uᴴ*U = 1) (h' : U*Uᴴ = 1) (hn : ‖turnBy U E-K‖ ≤ τ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hτ : 8*(|β| * τ) ≤ σ^2) (X : Matrix ι ι ℂ) :
    thermalNorm E β X ≤ thermalNorm K β (turnBy U X)+σ*‖X‖ ∧ thermalNorm K β (turnBy U X) ≤ thermalNorm E β X+σ*‖X‖ := by
  have h₁ := gibbs_transport hE hK h h' hn (β:=β) (Xᴴ*X)
  rw [turnBy_mul h,turnBy_star] at h₁
  have h₂ : ‖gibbs E β (Xᴴ*X)-gibbs K β ((turnBy U X)ᴴ*turnBy U X)‖ ≤ (σ*‖X‖)^2 := by
    refine h₁.trans ?_
    have h₃ : ‖Xᴴ*X‖ ≤ ‖X‖^2 := (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose,sq])
    calc _ ≤ σ^2*‖X‖^2 := mul_le_mul hτ h₃ (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₃ := (Complex.abs_re_le_norm _).trans h₂
  rw [Complex.sub_re,← thermalNorm_sq E β X hE,← thermalNorm_sq K β _ hK,abs_le] at h₃
  have h₄ : 0 ≤ σ*‖X‖ := by positivity
  have h₅ := thermalNorm_nonneg E β X
  have h₆ := thermalNorm_nonneg K β (turnBy U X)
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg h₆ h₄]
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg h₅ h₄]

end Transport

section Sides
variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {T : Steps (Joint α d n)} {w : ℕ}

variable (T) in
/-- The operators in the past or in the future of a cut. -/
def InSide (b : Bool) (c : ℕ) (X : Joint α d n) : Prop := if b then X ∈ box α d n 0 c else Later T c X

/-- A cut that is moved so that its past or its future becomes larger. -/
def wider (b : Bool) (c l : ℕ) : ℕ := if b then c+l else c-l

theorem InSide.sub {b : Bool} {c : ℕ} {X Y : Joint α d n} (h : InSide T b c X) (h' : InSide T b c Y) : InSide T b c (X-Y) := by
  cases b
  · change turnBy _ (X-Y) ∈ _
    rw [turnBy_sub]
    exact Submodule.sub_mem _ h h'
  · exact Submodule.sub_mem _ h h'

theorem InSide.wider {b : Bool} {c l l' : ℕ} (h : l ≤ l') {X : Joint α d n} (hX : InSide T b (wider b c l) X) : InSide T b (wider b c l') X := by
  cases b
  · exact Later.mono (Nat.sub_le_sub_left h c) hX
  · exact box_mono le_rfl (Nat.add_le_add_left h c) hX

/-- An operator near a cut in the original coordinates. -/
theorem local_inside (h : RowSystem T w) {m x lo hi : ℕ} (hm : m+w ≤ x) (hx : x+w ≤ n) (hl : lo ≤ m) (hh : x ≤ hi) {Z : Joint α d n}
    (hZ : Z ∈ box α d n lo hi) (hn : hi ≤ n) (b : Bool) : InSide T b (if b then hi else lo) (turnBy (rowMatrix T 0 x)ᴴ Z) := by
  have hU := rowMatrix_unit (T:=T) 0 x
  cases b
  · change Later T lo _
    have h₁ : Later T lo (turnBy (rowMatrix T 0 x)ᴴ Z) ↔ turnBy (rowMatrix T x n*(join T m x (x+w) : Joint α d n)) Z ∈ box α d n lo n := by
      rw [Later,h.split_row (Nat.zero_le m) hm hx,← turnBy_comp _ (rowMatrix T 0 x),turnBy_restore hU.1]
    rw [h₁]
    exact turn_box (OnSites.mul ((h.sites (by omega)).mono (between_mono (by omega) le_rfl)) ((h.join_sites (by omega)).mono
      (between_mono hl hx))) (box_mono le_rfl hn hZ)
  · exact turn_box (OnSites.star ((h.sites (Nat.zero_le x)).mono (between_mono le_rfl hh))) (box_mono (Nat.zero_le _) le_rfl hZ)

/-- The local parts of the projection at one cut, in the original coordinates. -/
structure Parts (T : Steps (Joint α d n)) (E : Joint α d n) (β : ℝ) (b : Bool) (x l g : ℕ) (c P ρ u : ℝ) (Y Q Z₁ Z₂ N t Q' : Joint α d n) : Prop where
  total : Q' = Z₁+Z₂+N+t+Q
  inside₁ : Later T (x-g) Z₁
  inside₂ : Z₂ ∈ box α d n 0 (x+g)
  inside₃ : InSide T b (wider b x g) N
  inside₄ : InSide T (!b) (wider (!b) x g) Q'
  norm₁ : ‖Z₁‖ ≤ c*P/ρ^2
  norm₂ : ‖Z₂‖ ≤ c*P/ρ^2
  norm₃ : ‖N‖ ≤ c*P
  norm₄ : ‖Q'‖ ≤ c*P
  size₁ : thermalNorm E β Z₁ ≤ c*(u+P*ρ^2)
  size₂ : thermalNorm E β Z₂ ≤ c*(u+P*ρ^2)
  size₃ : thermalNorm E β N ≤ c*(u+P*ρ^2)
  size₄ : thermalNorm E β t ≤ c*(P*ρ)
  far : ∀ F, Later T (x+l) F → ‖gibbs E β (Fᴴ*Z₁)‖ ≤ c*(P*ρ^6)*‖F‖
  past : ∀ F ∈ box α d n 0 x, ‖gibbs E β (Fᴴ*Z₂)‖ ≤ c*(P*ρ^6)*‖F‖
  known : ∀ F, InSide T b x F → ‖gibbs E β (Fᴴ*N)‖ ≤ c*(P*ρ^8)*‖F‖
  rest : ∀ F, InSide T (!b) x F → ‖gibbs E β (Fᴴ*(Y-Q'))‖ ≤ c*(P*ρ^8)*‖F‖

/-- A family of operators with a small part on one side of the cuts. -/
structure SmallPart (T : Steps (Joint α d n)) (E : Joint α d n) (β : ℝ) (b : Bool) {N : ℕ} (pos : Fin N → ℕ) (g : ℕ) (P κ ω : ℝ) (Y Q : Fin N → Joint α d n) : Prop where
  bound : ∀ x, ‖Q x‖ ≤ P
  inside : ∀ x, InSide T b (wider b (pos x) g) (Q x)
  orthogonal : ∀ x F, InSide T b (pos x) F → ‖gibbs E β (Fᴴ*(Y x-Q x))‖ ≤ κ*‖F‖
  size : ∀ x, thermalNorm E β (Q x) ≤ ω
  waves : Waves E β Q ω

end Sides

section System
variable {d n k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ) (η : Bond d)
  {α : Type} [Fintype α] [DecidableEq α]

/-- The frames and the energies at the cuts of a part of a chain. -/
structure CutSystem {δ : ℝ} (G : Rotor α K δ) (T : Steps (Joint α d (n+1))) (w s N : ℕ) (E : Joint α d (n+1)) (B v τ : ℝ) where
  rows : RowSystem T w
  space : s+N+(k+l)+w ≤ n+1
  frame : ∀ x : Fin N, RowFrame W₁ W₂ W K h C G T (s+x) (show s+x+(k+l) ≤ n+1 by have := x.isLt; omega)
  herm : Eᴴ = E
  V : Fin N → Joint α d (n+1)
  V_herm : ∀ x, (V x)ᴴ = V x
  V_sites : ∀ x : Fin N, OnSites (between (n+1) (s+x) (s+x+(k+l+w))) (V x)
  V_norm : ∀ x, ‖V x‖ ≤ B
  V_turn : ∀ x i j, ‖⁅auxHom α (Cfg d (n+1)) (G.at' 0 i j),V x⁆‖ ≤ v
  near : ∀ x : Fin N, ‖turnBy (rowMatrix T 0 (s+x+k)) E-cutEnergy η α (V x)‖ ≤ τ

variable (p : Sensor S₁ S₂)

set_option maxHeartbeats 1000000 in
/-- The local parts at one cut of a system. -/
theorem cut_parts (hC : 0 ≤ C) (hK : 0 ≤ K) (β B : ℝ) {w : ℕ} (hw : w ≤ l) (hw' : w ≤ k) (hp : Inner p (l-w)) {q : ℝ} (hq : 1 < q) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ}, c*Real.sqrt δ ≤ 1 →
      ∀ {T : Steps (Joint α d (n+1))} {s N : ℕ} {E : Joint α d (n+1)} {v τ : ℝ} (D : CutSystem W₁ W₂ W K h C η G T w s N E B v τ)
        (j r g : ℕ) (b : Bool) (x : Fin N) {Y Q : Joint α d (n+1)} {P ρ e a μ κ ω : ℝ}, 0 < ρ → ρ ≤ 1 → 1 ≤ P → 0 ≤ κ →
        κ+16*(|β| * τ)*P ≤ ρ^8 → (1/q)^j ≤ ρ^8 → δ^h ≤ ρ^8 → ω+e+a+(δ+v)*μ ≤ P → s+x+(k+l+w)+(r+j+2) ≤ n+1 →
        turnBy (rowMatrix T 0 (s+x+k)) Y ∈ box α d (n+1) (s+x-r) (s+x+(k+l+w)+r) → ‖Y‖ ≤ P → ‖Q‖ ≤ P →
        InSide T b (wider b (s+x+k) g) Q → (∀ F, InSide T b (s+x+k) F → ‖gibbs E β (Fᴴ*(Y-Q))‖ ≤ κ*‖F‖) → thermalNorm E β Q ≤ ω →
        thermalNorm (cutEnergy η α (D.V x)) β (turnBy (rowMatrix T 0 (s+x+k)) Y) ≤ μ →
        thermalNorm (reference η α n (s+x) (s+x+(k+l+w))) β ((rowSides η (D.frame x) D.rows hw hp β).side K h C (!b)
          (turnBy (rowMatrix T 0 (s+x+k)) Y*shift (cutEnergy η α (D.V x)) (reference η α n (s+x) (s+x+(k+l+w))) β)) ≤ e →
        (∀ i i', thermalNorm (cutEnergy η α (D.V x)) β ⁅auxHom α (Cfg d (n+1)) (G.at' 0 i i'),turnBy (rowMatrix T 0 (s+x+k)) Y⁆ ≤ a) →
        ∃ Z₁ Z₂ Z₃ t Q' : Joint α d (n+1), Parts T E β b (s+x+k) l (k+l+w+(r+j+2)+g) c P ρ (ω+e+a+(δ+v)*μ) Y Q Z₁ Z₂ Z₃ t Q' := by
  obtain ⟨c₀,hc₀,h₀⟩ := exists_pieces W₁ W₂ W K h C η p hC hK β B (k+l+w) hq
  refine ⟨11*c₀,by linarith,fun {n α} _ _ _ {δ G} hx {T s N E v τ} D j r g b x {Y Q P ρ e a μ κ ω} hρ hρ₁ hP hκ hκρ hj hδh hu hn hyb hy hY hQs hR hω
    hμ he ha => ?_⟩
  have hxl := x.isLt
  have hsp := D.space
  let F := D.frame x
  let U := rowMatrix T 0 (s+x+k)
  let S := rowSides η F D.rows hw hp β
  let Ka := cutEnergy η α (D.V x)
  let H := reference η α n (s+x) (s+x+(k+l+w))
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := rowMatrix_unit 0 (s+x+k)
  have hE := D.herm
  have hKa : Kaᴴ = Ka := by
    change (_+_)ᴴ = _+_
    rw [conjTranspose_add,conjTranspose_siteHom,bondEnergy_herm,D.V_herm]
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hτ : 0 ≤ |β| * τ := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (D.near x))
  have hτP : 0 ≤ (|β| * τ)*P := mul_nonneg hτ hP₀.le
  have hτ₁ : |β| * τ ≤ (|β| * τ)*P := le_mul_of_one_le_right hτ hP
  have hτ₂ : 8*(|β| * τ) ≤ (ρ^4)^2 := by
    have : (ρ^4)^2 = ρ^8 := by ring
    linarith
  have hτ₃ : 8*(|β| * τ) ≤ ρ^8 := by linarith
  have hσ : 0 ≤ ρ^4 := by positivity
  have hside (b' : Bool) {A : Joint α d (n+1)} : S.side K h C b' (turnBy U A) = turnBy U A ↔ InSide T b' (s+x+k) A := by
    cases b'
    · exact future_iff η F D.rows hw hw' hp β
    · exact past_iff η F D.rows hw hp β
  have hg (X : Joint α d (n+1)) := gibbs_transport hE hKa hU.2 hU.1 (D.near x) (β:=β) X
  have hs (X : Joint α d (n+1)) := size_transport hE hKa hU.2 hU.1 (D.near x) (β:=β) hσ hτ₂ X
  have hpair {F₀ X : Joint α d (n+1)} {m : ℝ} (hX : ‖X‖ ≤ m) :
      ‖gibbs E β (F₀ᴴ*X)-gibbs Ka β ((turnBy U F₀)ᴴ*turnBy U X)‖ ≤ 8*(|β| * τ)*m*‖F₀‖ := by
    have k₁ := hg (F₀ᴴ*X)
    rw [turnBy_mul hU.2,turnBy_star] at k₁
    refine k₁.trans ?_
    have k₂ : ‖F₀ᴴ*X‖ ≤ ‖F₀‖*m := by
      refine (norm_mul_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      gcongr
    calc _ ≤ 8*(|β| * τ)*(‖F₀‖*m) := mul_le_mul_of_nonneg_left k₂ (by linarith)
      _ = _ := by ring
  have hsub (X X' : Joint α d (n+1)) : turnBy U X-turnBy U X' = turnBy U (X-X') := (turnBy_sub U X X').symm
  have hRem : Remainder Ka β (S.side K h C b) (ρ^8) (ω+P*ρ^4) (turnBy U Y) (turnBy U Q) := by
    constructor
    · intro A hA
      let A₀ := turnBy Uᴴ A
      have k₁ : A = turnBy U A₀ := (turnBy_restore hU.1 A).symm
      rw [k₁] at hA ⊢
      have k₂ := hR A₀ ((hside b).mp hA)
      have k₃ := hpair (F₀:=A₀) (X:=Y-Q) (m:=2*P) ((norm_sub_le _ _).trans (by linarith))
      rw [hsub,turnBy_norm_eq hU.2]
      have k₄ := norm_sub_norm_le (gibbs Ka β ((turnBy U A₀)ᴴ*turnBy U (Y-Q))) (gibbs E β (A₀ᴴ*(Y-Q)))
      rw [norm_sub_rev] at k₄
      have k₅ : (κ+8*(|β| * τ)*(2*P))*‖A₀‖ ≤ ρ^8*‖A₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    · refine (hs Q).2.trans ?_
      have : ρ^4*‖Q‖ ≤ P*ρ^4 := by rw [mul_comm]; gcongr
      linarith
  have hρ₄ : ρ^4 ≤ 1 := pow_le_one₀ hρ.le hρ₁
  have hP₄ : P*ρ^4 ≤ P := mul_le_of_le_one_right hP₀.le hρ₄
  obtain ⟨z₁,z₂,z₃,z₄,z₅,hz⟩ := h₀ F.frame ((mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hx)
    (show s+x+(k+l) ≤ n+1 by omega) (Nat.le_add_right _ _) (endTurn F D.rows hw hp) (D.V_herm x) (D.V_sites x) (D.V_norm x) j r b
    (P:=2*P) (e:=e) (a:=a) (v:=v) (μ:=μ) (κ:=ρ^8) (w:=ω+P*ρ^4) hρ hρ₁ (by linarith) le_rfl hj hδh (by change ω+P*ρ^4+e+a+(δ+v)*μ ≤ _; linarith)
    hyb ((turnBy_norm_eq hU.2 Y).le.trans (by linarith)) ((turnBy_norm_eq hU.2 Q).le.trans (by linarith)) hRem (by positivity) hμ he ha (D.V_turn x)
  let g' := k+l+w+(r+j+2)+g
  let u := ω+e+a+(δ+v)*μ
  have hu' : ω+P*ρ^4+e+a+(δ+v)*μ = u+P*ρ^4 := by simp only [u]; ring
  have hu₀ : 0 ≤ u := by
    have k₁ : 0 ≤ ω := (thermalNorm_nonneg _ _ _).trans hω
    have k₂ : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans he
    have k₃ : 0 ≤ a := (thermalNorm_nonneg _ _ _).trans (ha 0 0)
    have k₄ : 0 ≤ v := (norm_nonneg _).trans (D.V_turn x 0 0)
    have k₅ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hμ
    have k₆ : 0 < δ := F.pos
    positivity
  have hback (X : Joint α d (n+1)) : turnBy U (turnBy Uᴴ X) = X := turnBy_restore hU.1 X
  have hnorm (X : Joint α d (n+1)) : ‖turnBy Uᴴ X‖ = ‖X‖ := by
    rw [← turnBy_norm_eq hU.2 (turnBy Uᴴ X),hback]
  have hin (b' : Bool) {X : Joint α d (n+1)} (hX : X ∈ box α d (n+1) (s+x-(r+j+2)) (s+x+(k+l+w)+(r+j+2))) :
      InSide T b' (wider b' (s+x+k) g') (turnBy Uᴴ X) := by
    have k₁ := local_inside D.rows (m:=s+x) (x:=s+x+k) (by omega) (by omega) (by omega) (by omega) hX hn b'
    cases b'
    · exact Later.mono (show s+x+k-g' ≤ s+x-(r+j+2) by simp only [g']; omega) k₁
    · exact box_mono le_rfl (show s+x+(k+l+w)+(r+j+2) ≤ s+x+k+g' by simp only [g']; omega) k₁
  have p₁ : ρ^8 ≤ ρ^6 := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
  have p₂ : ρ^4 ≤ ρ^2 := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
  have p₃ : ρ^2 ≤ ρ := by simpa using pow_le_pow_of_le_one hρ.le hρ₁ (show 1 ≤ 2 by omega)
  have hc₀P : 0 ≤ c₀*P := by positivity
  have hsz {X : Joint α d (n+1)} (h₁ : thermalNorm Ka β X ≤ c₀*(u+P*ρ^4+2*P*ρ^4)) (h₂ : ‖X‖ ≤ c₀*(2*P)/ρ^2) :
      thermalNorm E β (turnBy Uᴴ X) ≤ 11*c₀*(u+P*ρ^2) := by
    have k₁ := (hs (turnBy Uᴴ X)).1
    rw [hback,hnorm] at k₁
    have k₂ : ρ^4*‖X‖ ≤ 2*(c₀*P*ρ^2) := by
      refine (mul_le_mul_of_nonneg_left h₂ hσ).trans_eq ?_
      field_simp
    have k₃ : c₀*P*ρ^4 ≤ c₀*P*ρ^2 := mul_le_mul_of_nonneg_left p₂ hc₀P
    have k₄ : 0 ≤ c₀*u := by positivity
    have k₅ : 0 ≤ c₀*P*ρ^2 := by positivity
    linarith
  have hpr {F₀ X X' : Joint α d (n+1)} {m y : ℝ} (hX : turnBy U X = X') (h₁ : ‖gibbs Ka β ((turnBy U F₀)ᴴ*X')‖ ≤ y*‖turnBy U F₀‖) (h₂ : ‖X‖ ≤ m) :
      ‖gibbs E β (F₀ᴴ*X)‖ ≤ (y+8*(|β| * τ)*m)*‖F₀‖ := by
    have k₁ := hpair (F₀:=F₀) h₂
    rw [hX] at k₁
    rw [turnBy_norm_eq hU.2] at h₁
    have k₂ := norm_sub_norm_le (gibbs E β (F₀ᴴ*X)) (gibbs Ka β ((turnBy U F₀)ᴴ*X'))
    linarith
  have hsmall (X : ℝ) (hX : 0 ≤ X) : 8*(|β| * τ)*X ≤ ρ^8*X := mul_le_mul_of_nonneg_right hτ₃ hX
  have hρ₂ : ρ^8*(c₀*(2*P)/ρ^2) = 2*(c₀*(P*ρ^6)) := by field_simp
  have hdiv : 0 ≤ c₀*(2*P)/ρ^2 := by positivity
  have hdiv' : c₀*(2*P)/ρ^2 ≤ 11*c₀*P/ρ^2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hPc : P ≤ c₀*P := le_mul_of_one_le_left hP₀.le hc₀
  have hP₂ : c₀*P ≤ c₀*P/ρ^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hc₀P (p₃.trans hρ₁)
  have hP₈ : 0 ≤ c₀*(P*ρ^8) := by positivity
  have hP₆ : 0 ≤ c₀*(P*ρ^6) := by positivity
  have hZ₃ : turnBy U (turnBy Uᴴ z₃) = z₃ := hback z₃
  refine ⟨turnBy Uᴴ z₁,turnBy Uᴴ z₂,turnBy Uᴴ z₃,turnBy Uᴴ z₄,turnBy Uᴴ z₅,
    ⟨?_,hin false hz.box₁,hin true hz.box₂,?_,hin (!b) hz.box₄,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hz.total,turnBy_add,turnBy_add,turnBy_add,turnBy_add,turnBy_remove hU.2]
  · have k₁ := hin b hz.box₃
    have k₂ : InSide T b (wider b (s+x+k) g') Q := hQs.wider (by simp only [g']; omega)
    have k₃ := k₁.sub k₂
    rwa [turnBy_add,turnBy_remove hU.2,add_sub_cancel_right] at k₃
  · rw [hnorm]
    exact hz.norm₁.trans hdiv'
  · rw [hnorm]
    exact hz.norm₂.trans hdiv'
  · rw [hnorm]
    exact hz.norm₃.trans (by linarith)
  · rw [hnorm]
    exact hz.norm₄.trans (by linarith)
  · exact hsz (by rw [← hu']; exact hz.size₁) hz.norm₁
  · exact hsz (by rw [← hu']; exact hz.size₂) hz.norm₂
  · refine hsz (by rw [← hu']; exact hz.size₃) (hz.norm₃.trans ?_)
    have : c₀*(2*P)/ρ^2 = 2*(c₀*P/ρ^2) := by ring
    linarith
  · have k₁ := (hs (turnBy Uᴴ z₄)).1
    rw [hback,hnorm] at k₁
    have k₂ : z₄ = z₅-z₁-z₂-z₃-turnBy U Q := by
      rw [hz.total]
      abel
    have k₃ : ‖z₄‖ ≤ 9*(c₀*P/ρ^2) := by
      rw [k₂]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add hz.norm₄ hz.norm₁)) hz.norm₂)) hz.norm₃)) (turnBy_norm_eq hU.2 Q).le).trans ?_)
      have : c₀*(2*P)/ρ^2 = 2*(c₀*P/ρ^2) := by ring
      linarith
    have k₄ : ρ^4*‖z₄‖ ≤ 9*(c₀*P*ρ^2) := by
      refine (mul_le_mul_of_nonneg_left k₃ hσ).trans_eq ?_
      field_simp
    have k₅ : c₀*P*ρ^2 ≤ c₀*P*ρ := mul_le_mul_of_nonneg_left p₃ hc₀P
    have k₆ := hz.size₄
    linarith
  · intro A hA
    have k₁ : S.far (turnBy U A) = turnBy U A := far_fixed η F D.rows hw hw' hp β (by omega)
      (by rwa [show s+x+k+l = s+x+(k+l) by omega] at hA)
    refine (hpr (hback z₁) (hz.far _ k₁) ((hnorm z₁).le.trans hz.norm₁)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hsmall _ hdiv
    linarith
  · intro A hA
    refine (hpr (hback z₂) (hz.past _ ((hside true).mpr hA)) ((hnorm z₂).le.trans hz.norm₂)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hsmall _ hdiv
    linarith
  · intro A hA
    refine (hpr (hback z₃) (hz.known _ ((hside b).mpr hA)) ((hnorm z₃).le.trans hz.norm₃)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hsmall (c₀*(2*P)) (by positivity)
    linarith
  · intro A hA
    have k₁ : turnBy U (Y-turnBy Uᴴ z₅) = turnBy U Y-z₅ := by rw [turnBy_sub,hback]
    have k₂ : ‖Y-turnBy Uᴴ z₅‖ ≤ 3*(c₀*P) := by
      have k₃ := norm_sub_le Y (turnBy Uᴴ z₅)
      rw [hnorm z₅] at k₃
      have k₄ := hz.norm₄
      linarith
    have k₃ := hz.rest _ ((hside (!b)).mpr hA)
    refine (hpr k₁ k₃ k₂).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hsmall (3*(c₀*P)) (by positivity)
    linarith

/-- If the parts on one side of the cuts are small, then this is true for the other side. -/
theorem wave_exchange (hC : 0 ≤ C) (hK : 0 ≤ K) (β B : ℝ) {w : ℕ} (hw : w ≤ l) (hw' : w ≤ k) (hp : Inner p (l-w)) {q : ℝ} (hq : 1 < q) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ}, c*Real.sqrt δ ≤ 1 →
      ∀ {T : Steps (Joint α d (n+1))} {s N : ℕ} {E : Joint α d (n+1)} {v τ : ℝ} (D : CutSystem W₁ W₂ W K h C η G T w s N E B v τ)
        (j r g : ℕ) (b : Bool) {Y Q : Fin N → Joint α d (n+1)} {P ρ e a μ κ ω : ℝ}, 0 < ρ → ρ ≤ 1 → 1 ≤ P → 0 ≤ κ →
        κ+16*(|β| * τ)*P ≤ ρ^8 → (1/q)^j ≤ ρ^8 → δ^h ≤ ρ^8 → ω+e+a+(δ+v)*μ ≤ P → s+N+(k+l+w)+(r+j+2) ≤ n+1 →
        (∀ x : Fin N, turnBy (rowMatrix T 0 (s+x+k)) (Y x) ∈ box α d (n+1) (s+x-r) (s+x+(k+l+w)+r)) → (∀ x, ‖Y x‖ ≤ P) →
        SmallPart T E β b (fun x : Fin N => s+x+k) g P κ ω Y Q →
        (∀ x : Fin N, thermalNorm (cutEnergy η α (D.V x)) β (turnBy (rowMatrix T 0 (s+x+k)) (Y x)) ≤ μ) →
        (∀ x : Fin N, thermalNorm (reference η α n (s+x) (s+x+(k+l+w))) β ((rowSides η (D.frame x) D.rows hw hp β).side K h C (!b)
          (turnBy (rowMatrix T 0 (s+x+k)) (Y x)*shift (cutEnergy η α (D.V x)) (reference η α n (s+x) (s+x+(k+l+w))) β)) ≤ e) →
        (∀ (x : Fin N) i i', thermalNorm (cutEnergy η α (D.V x)) β
          ⁅auxHom α (Cfg d (n+1)) (G.at' 0 i i'),turnBy (rowMatrix T 0 (s+x+k)) (Y x)⁆ ≤ a) →
        ∃ Q' : Fin N → Joint α d (n+1), SmallPart T E β (!b) (fun x : Fin N => s+x+k) (k+l+w+(r+j+2)+g) (c*P) (c*(P*ρ^8))
          (c*(Real.sqrt (k+l+w+(r+j+2)+g : ℕ)*(ω+e+a+(δ+v)*μ)+(Real.sqrt (k+l+w+(r+j+2)+g : ℕ)+Real.sqrt N)*(P*ρ))) Y Q' := by
  obtain ⟨c₀,hc₀,h₀⟩ := cut_parts W₁ W₂ W K h C η p hC hK β B hw hw' hp hq
  refine ⟨11*c₀,by linarith,fun {n α} _ _ _ {δ G} hx {T s N E v τ} D j r g b {Y Q P ρ e a μ κ ω} hρ hρ₁ hP hκ hκρ hj hδh hu hn hyb hy hQ hμ he ha => ?_⟩
  have hex (x : Fin N) := h₀ ((mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hx) D j r g b x hρ hρ₁ hP hκ hκρ hj hδh hu
    (by have := x.isLt; omega) (hyb x) (hy x) (hQ.bound x) (hQ.inside x) (hQ.orthogonal x) (hQ.size x) (hμ x) (he x) (ha x)
  choose Z₁ Z₂ Z₃ t Q' hz using hex
  let g' := k+l+w+(r+j+2)+g
  let u := ω+e+a+(δ+v)*μ
  have hE := D.herm
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact ⟨Q',⟨fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun c hc => by
      rw [univ_eq_empty,sum_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
      exact (thermalNorm_le E β _ hE).trans norm_zero.le⟩⟩
  have hu₀ : ω ≤ u ∧ 0 ≤ u := by
    let x : Fin N := ⟨0,hN⟩
    have k₁ : 0 ≤ ω := (thermalNorm_nonneg _ _ _).trans (hQ.size x)
    have k₂ : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans (he x)
    have k₃ : 0 ≤ a := (thermalNorm_nonneg _ _ _).trans (ha x 0 0)
    have k₄ : 0 ≤ v := (norm_nonneg _).trans (D.V_turn x 0 0)
    have k₅ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans (hμ x)
    have k₆ : 0 < δ := (D.frame x).pos
    have k₇ : 0 ≤ (δ+v)*μ := by positivity
    constructor
    · simp only [u]
      linarith
    · simp only [u]
      linarith
  let w₁ := c₀*(u+P*ρ^2)
  let κ₁ := (c₀*(P*ρ^2))^2
  have hc₁ : 0 < c₀ := by linarith
  have hw₁ : 0 ≤ w₁ := mul_nonneg hc₁.le (add_nonneg hu₀.2 (by positivity))
  have hκ₁ : 0 ≤ κ₁ := sq_nonneg _
  have hpos (x y : Fin N) (hxy : x.val+(g'+l) ≤ y.val) : s+x+k+l+g' ≤ s+y+k := by omega
  have hκ₂ (m : ℝ) (hm : m ≤ c₀*P/ρ^2) : c₀*(P*ρ^6)*m ≤ κ₁ := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
    simp only [κ₁]
    field_simp
  have v₁ : Waves E β Z₁ (Real.sqrt (2*(g'+l : ℕ))*w₁+Real.sqrt (N*κ₁)) := Waves.of_gap hE hκ₁ hw₁ (fun x => (hz x).size₁) fun x y hxy => by
    rw [Waves.pair_flip hE]
    refine ((hz x).far (Z₁ y) (Later.mono ?_ (hz y).inside₁)).trans (hκ₂ _ (hz y).norm₁)
    have := hpos x y hxy
    omega
  have v₂ : Waves E β Z₂ (Real.sqrt (2*(g'+l : ℕ))*w₁+Real.sqrt (N*κ₁)) := Waves.of_gap hE hκ₁ hw₁ (fun x => (hz x).size₂) fun x y hxy => by
    refine ((hz y).past (Z₂ x) (box_mono le_rfl ?_ (hz x).inside₂)).trans (hκ₂ _ (hz x).norm₂)
    have := hpos x y hxy
    omega
  have hN₃ (x : Fin N) : c₀*(P*ρ^8)*‖Z₃ x‖ ≤ κ₁ := by
    have k₁ : c₀*(P*ρ^8)*‖Z₃ x‖ ≤ c₀*(P*ρ^8)*(c₀*P) := mul_le_mul_of_nonneg_left (hz x).norm₃ (by positivity)
    have k₂ : ρ^8 ≤ ρ^4 := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
    refine k₁.trans ?_
    calc c₀*(P*ρ^8)*(c₀*P) = (c₀*P)^2*ρ^8 := by ring
      _ ≤ (c₀*P)^2*ρ^4 := mul_le_mul_of_nonneg_left k₂ (sq_nonneg _)
      _ = κ₁ := by simp only [κ₁]; ring
  have v₃ : Waves E β Z₃ (Real.sqrt (2*(g'+l : ℕ))*w₁+Real.sqrt (N*κ₁)) := Waves.of_gap hE hκ₁ hw₁ (fun x => (hz x).size₃) fun x y hxy => by
    have k₁ := hpos x y hxy
    cases b
    · rw [Waves.pair_flip hE]
      refine ((hz x).known (Z₃ y) (Later.mono (show s+x+k ≤ s+y+k-g' by omega) (hz y).inside₃)).trans (hN₃ y)
    · refine ((hz y).known (Z₃ x) (box_mono le_rfl (show s+x+k+g' ≤ s+y+k by omega) (hz x).inside₃)).trans (hN₃ x)
  have v₄ : Waves E β t (Real.sqrt N*(c₀*(P*ρ))) := Waves.of_size hE (fun x => (hz x).size₄) (by positivity)
  let R := Real.sqrt (g' : ℕ)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ g' by simp only [g']; omega))
  have hR₁ : Real.sqrt (2*(g'+l : ℕ)) ≤ 2*R := by
    rw [show 2*R = Real.sqrt (4*(g' : ℕ)) by
      rw [Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have : g'+l ≤ 2*g' := by simp only [g']; omega
    exact_mod_cast (show 2*(g'+l) ≤ 4*g' by omega)
  have hR₂ : Real.sqrt (N*κ₁) = Real.sqrt N*(c₀*(P*ρ^2)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (by positivity)]
  have p₁ : ρ^2 ≤ ρ := by simpa using pow_le_pow_of_le_one hρ.le hρ₁ (show 1 ≤ 2 by omega)
  have hw₂ : w₁ ≤ c₀*(u+P*ρ) := by
    simp only [w₁]
    gcongr
  have hM := Real.sqrt_nonneg (N : ℝ)
  have hu₁ := hu₀.2
  have hPρ : 0 ≤ P*ρ := by positivity
  have hone : Real.sqrt (2*(g'+l : ℕ))*w₁+Real.sqrt (N*κ₁) ≤ c₀*(2*(R*u)+2*(R*(P*ρ))+Real.sqrt N*(P*ρ)) := by
    rw [hR₂]
    have k₁ : Real.sqrt (2*(g'+l : ℕ))*w₁ ≤ 2*R*(c₀*(u+P*ρ)) := mul_le_mul hR₁ hw₂ hw₁ (by linarith)
    have k₂ : Real.sqrt N*(c₀*(P*ρ^2)) ≤ Real.sqrt N*(c₀*(P*ρ)) := by gcongr
    linarith
  have hRu : u ≤ R*u := le_mul_of_one_le_left hu₁ hR
  have hRP : P*ρ ≤ R*(P*ρ) := le_mul_of_one_le_left hPρ hR
  have hcu : u ≤ c₀*(R*u) := hRu.trans (le_mul_of_one_le_left (by positivity) hc₀)
  have hsum : 3*(c₀*(2*(R*u)+2*(R*(P*ρ))+Real.sqrt N*(P*ρ)))+Real.sqrt N*(c₀*(P*ρ))+u ≤ 11*c₀*(R*u+(R+Real.sqrt N)*(P*ρ)) := by
    have k₁ : 0 ≤ c₀*(R*u) := by positivity
    have k₂ : 0 ≤ c₀*(R*(P*ρ)) := by positivity
    have k₃ : 0 ≤ c₀*(Real.sqrt N*(P*ρ)) := by positivity
    linarith
  have hfun : Q' = fun x => Z₁ x+Z₂ x+Z₃ x+t x+Q x := funext fun x => (hz x).total
  refine ⟨Q',⟨fun x => (hz x).norm₄.trans (by have : 0 ≤ c₀*P := by positivity
                                              linarith),fun x => (hz x).inside₄,fun x A hA => ((hz x).rest A hA).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)),fun x => ?_,?_⟩⟩
  · rw [(hz x).total]
    refine (thermalNorm_add E β _ _ hE).trans ((add_le_add ((thermalNorm_add E β _ _ hE).trans (add_le_add ((thermalNorm_add E β _ _ hE).trans
      (add_le_add ((thermalNorm_add E β _ _ hE).trans (add_le_add (hz x).size₁ (hz x).size₂)) (hz x).size₃)) (hz x).size₄)) (hQ.size x)).trans ?_)
    change w₁+w₁+w₁+c₀*(P*ρ)+ω ≤ 11*c₀*(R*u+(R+Real.sqrt N)*(P*ρ))
    have k₁ : 0 ≤ c₀*(R*u) := by positivity
    have k₂ : c₀*u ≤ c₀*(R*u) := mul_le_mul_of_nonneg_left hRu hc₁.le
    have k₃ : c₀*(P*ρ) ≤ c₀*(R*(P*ρ)) := mul_le_mul_of_nonneg_left hRP hc₁.le
    have k₄ : 0 ≤ c₀*(Real.sqrt N*(P*ρ)) := by positivity
    have k₅ : 0 ≤ c₀*(R*(P*ρ)) := by positivity
    linarith [hu₀.1]
  · rw [hfun]
    refine Waves.mono (Waves.add hE (Waves.add hE (Waves.add hE (Waves.add hE v₁ v₂) v₃) v₄) hQ.waves) ?_
    exact le_trans (by linarith [hu₀.1]) hsum

end System
end Kpz.ThermalCorrected
