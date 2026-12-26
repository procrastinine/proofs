import Kpz.ThermalPressure.ListLocal
import Kpz.ThermalPressure.RowBuffer
import Kpz.ThermalPressure.CutSample
import Kpz.ThermalPressure.KernelWidth

/-!
# Local approximations at every inverse temperature

The register of a row of length at most `3N` is forgotten after `N²` sites
if the angle of its rapidity is bounded below, up to a power of the angle
and a logarithm. The vector of a list of such rows is therefore close to a
local observable whose support is this length times the number of rows. The
error is smaller than any given power of `1/N`.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalDefect.Slots Kpz.Profile Kpz.ThermalRegister Kpz.ThermalHierarchy
open Kpz.ThermalRegister.Casimir (angle angle_pos angle_le_one)
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

/-- The packet constant grows at most linearly in the support. -/
lemma GibbsLimit.packetFactor_linear {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)
    (r : ℕ) : G.packetFactor r ≤ (4*G.margin+1+G.tailMass)*((r:ℝ)+1) := by
  have h₀ := G.tailMass_nonneg
  have h₁ : (0:ℝ) ≤ G.margin := Nat.cast_nonneg _
  have h₂ : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h₃ : 1 ≤ 4*G.margin*(r:ℝ)+1+G.tailMass := by nlinarith [mul_nonneg h₁ h₂]
  unfold GibbsLimit.packetFactor
  refine (Real.sqrt_le_iff.mpr ⟨by linarith,le_self_pow₀ h₃ two_ne_zero⟩).trans ?_
  nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₀ h₂]

/-- The buffer constant is polynomial in the constant of the decay. -/
lemma bufferConstant_poly {K : ℝ} (hK : 1 ≤ K) (P : ℕ) :
    bufferConstant K P ≤ (5^(P+1)*(Real.exp 1*P.factorial))*K^(P+2) := by
  have h₁ : 1+4*K ≤ 5*K := by linarith
  unfold bufferConstant
  calc _ ≤ K*(5*K)^P*(Real.exp 1*P.factorial)*(5*K) := by gcongr
    _ = _ := by ring

end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel

lemma log_square {x : ℝ} (hx : 1 ≤ x) : Real.log x^2 ≤ x := by
  have h₀ : 0 < x := by linarith
  have h₁ : Real.log x = 2*Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt h₀.le]; ring
  have h₂ : 0 ≤ Real.log (Real.sqrt x) := Real.log_nonneg (Real.one_le_sqrt.mpr hx)
  have h₃ : Real.log (Real.sqrt x) ≤ Real.sqrt x/2 := by
    have h₄ := Real.add_one_le_exp (Real.log (Real.sqrt x)-1)
    rw [Real.exp_sub,Real.exp_log (Real.sqrt_pos.mpr h₀)] at h₄
    have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h₆ : Real.sqrt x/Real.exp 1 ≤ Real.sqrt x/2 := by gcongr
    linarith
  have h₄ := pow_le_pow_left₀ h₂ h₃ 2
  rw [div_pow,Real.sq_sqrt h₀.le] at h₄
  rw [h₁,mul_pow]
  linarith

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {m : ℕ} [NeZero m] {c : Flows}
  (hc : Periodic.width c + 1 ≤ m)

omit [NeZero d] in
lemma width_span (i : RowIndex d) : ((span i:ℕ):ℝ) = Fusion.width i := by
  rw [span,Fusion.width]; push_cast; rfl

/-- The register estimate with constants that are common to all heights. -/
theorem row_decay (β : ℝ) : ∃ (K T : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ (i : RowIndex d) (u : ℝ),
    T ≤ Fusion.width i*angle (Fusion.width i) u^18 →
      BufferDecay (K/angle (Fusion.width i) u^P) P (span i)
        (weightedStep ((square D hS (rank_bound site)).cellEnergy hc) β
          (cellGate (rowGate (rectangleRow hS D (register i)) u) m)) := by
  choose K T P hK h using height_buffer hS D hc β
  obtain ⟨K₀,hK₀⟩ : ∃ K₀, ∀ j, K j ≤ K₀ := (Set.finite_range K).bddAbove.imp fun _ h j => h ⟨j,rfl⟩
  obtain ⟨T₀,hT₀⟩ : ∃ T₀, ∀ j, T j ≤ T₀ := (Set.finite_range T).bddAbove.imp fun _ h j => h ⟨j,rfl⟩
  obtain ⟨P₀,hP₀⟩ : ∃ P₀, ∀ j, P j ≤ P₀ := (Set.finite_range P).bddAbove.imp fun _ h j => h ⟨j,rfl⟩
  refine ⟨max 1 K₀,T₀,P₀,le_max_left _ _,fun i u hu => ?_⟩
  obtain ⟨j,k⟩ := i
  have hw : Fusion.width ((j,k) : RowIndex d) = ((k+1:ℕ):ℝ) := (width_span (j,k)).symm
  rw [hw] at hu ⊢
  have h₁ := (h j k u ((hT₀ j).trans hu)).1
  have hs : (0:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have hγ := angle_pos hs u
  have hγ₁ := angle_le_one ((k+1:ℕ):ℝ) u
  have hKj := hK j
  refine decay_mono h₁ (by positivity) (Nat.succ_le_succ (Nat.zero_le k)) ?_ (hP₀ j)
  exact div_le_div₀ (by linarith [le_max_left 1 K₀]) ((hK₀ j).trans (le_max_right _ _)) (by positivity)
    (pow_le_pow_of_le_one hγ.le hγ₁ (hP₀ j))

variable {hS D hc} {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}

/-- The scale of the errors for rows of length at most `3N`. -/
private lemma scale_exists {K : ℝ} (hK : 1 ≤ K) (P ν : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ N γ : ℝ, 2 ≤ N →
    1/N ≤ γ → γ ≤ 1 → ∃ U : ℕ, N ≤ U ∧ 9*N^2 ≤ U ∧ bufferConstant (K/γ^P) P ≤ U ∧
      (bufferLength (K/γ^P) P ν U : ℝ) ≤ C*(1/γ)^P*Real.log N^2 := by
  obtain ⟨B,hB⟩ : ∃ B, B = 5^(P+1)*(Real.exp 1*P.factorial)*K^(P+2) := ⟨_,rfl⟩
  have hB₀ : 0 < B := by rw [hB]; positivity
  obtain ⟨q,hq⟩ : ∃ q, q = P*(P+2)+2 := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F, F = 2*(B+10) := ⟨_,rfl⟩
  have hF₀ : 1 ≤ F := by rw [hF]; linarith
  have hl₂ := Real.log_two_gt_d9
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 2*Real.log F+q := ⟨_,rfl⟩
  have hZ₀ : 0 ≤ Z := by rw [hZ]; have := Real.log_nonneg hF₀; positivity
  refine ⟨2*K*((2*P+ν+3:ℕ):ℝ)*Z^2+4,by
    have : 0 ≤ 2*K*((2*P+ν+3:ℕ):ℝ)*Z^2 := by positivity
    linarith,fun N γ hN hγ hγ₁ => ?_⟩
  have hN₀ : 0 < N := by linarith
  have hN₁ : 1 ≤ N := by linarith
  have hγ₀ : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hγN : 1/γ ≤ N := by
    rw [div_le_iff₀ hγ₀]
    rwa [div_le_iff₀ hN₀,mul_comm] at hγ
  have hKγ : 1 ≤ K/γ^P := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ hγ₀.le hγ₁).trans hK
  have hKγ₂ : K/γ^P = K*(1/γ)^P := by rw [one_div,inv_pow]; rfl
  obtain ⟨y,hy⟩ : ∃ y, y = (B+9)*N^q := ⟨_,rfl⟩
  have hNq : 1 ≤ N^q := one_le_pow₀ hN₁
  have hy₀ : 0 ≤ y := by rw [hy]; positivity
  have hyU := Nat.le_ceil y
  have hUy := (Nat.ceil_lt_add_one hy₀).le
  have hq₂ : N^2 ≤ N^q := pow_le_pow_right₀ hN₁ (by omega)
  have hq₁ : N ≤ N^q := le_self_pow₀ hN₁ (by omega)
  refine ⟨⌈y⌉₊,?_,?_,?_,?_⟩
  · refine le_trans ?_ hyU
    rw [hy]; nlinarith
  · refine le_trans ?_ hyU
    rw [hy]; nlinarith
  · refine (bufferConstant_poly hKγ P).trans (le_trans ?_ hyU)
    have h₁ : (K/γ^P)^(P+2) ≤ K^(P+2)*N^q := by
      rw [hKγ₂,mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((1/γ)^P)^(P+2) ≤ (N^P)^(P+2) := by gcongr
        _ = N^(P*(P+2)) := by rw [← pow_mul]
        _ ≤ N^q := pow_le_pow_right₀ hN₁ (by omega)
    calc _ ≤ 5^(P+1)*(Real.exp 1*P.factorial)*(K^(P+2)*N^q) := by gcongr
      _ = B*N^q := by rw [hB]; ring
      _ ≤ y := by rw [hy]; gcongr; linarith
  · have hU₁ : (1:ℝ) ≤ ⌈y⌉₊ := by
      refine le_trans ?_ hyU
      rw [hy]; nlinarith
    have hlN : 1/2 ≤ Real.log N := by
      have := Real.log_le_log (by norm_num) hN
      linarith
    have h₁ : Real.log (2*(⌈y⌉₊:ℝ)) ≤ Z*Real.log N := by
      have h₂ : 2*(⌈y⌉₊:ℝ) ≤ F*N^q := by
        have h₃ : 2*(y+1) ≤ F*N^q := by rw [hy,hF]; nlinarith
        linarith
      refine (Real.log_le_log (by linarith) h₂).trans ?_
      rw [Real.log_mul (by linarith) (by positivity),Real.log_pow,hZ,add_mul]
      have h₃ := Real.log_nonneg hF₀
      nlinarith
    have h₂ : 0 ≤ Real.log (2*(⌈y⌉₊:ℝ)) := Real.log_nonneg (by linarith)
    refine (bufferLength_bound (by linarith) P ν ⌈y⌉₊).trans ?_
    have h₃ : Real.log (2*(⌈y⌉₊:ℝ))^2 ≤ (Z*Real.log N)^2 := pow_le_pow_left₀ h₂ h₁ 2
    have h₄ : 1 ≤ (1/γ)^P := one_le_pow₀ ((one_le_div hγ₀).mpr hγ₁)
    have h₅ : 1 ≤ 4*((1/γ)^P*Real.log N^2) := by
      have h₆ : 1/4 ≤ Real.log N^2 := by
        have := pow_le_pow_left₀ (by norm_num) hlN 2
        linarith
      nlinarith
    rw [hKγ₂]
    calc _ ≤ 2*(K*(1/γ)^P)*((2*P+ν+3:ℕ):ℝ)*(Z*Real.log N)^2 + 4*((1/γ)^P*Real.log N^2) := by
          gcongr
      _ = _ := by ring

lemma list_cost {ι : Type} {l : List ι} {c : ι → ℕ} {B : ℝ} (h : ∀ i ∈ l, (c i:ℝ) ≤ B) :
    ((l.map c).sum:ℝ) ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₁ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have h₂ := h i List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons]
    push_cast at h₁ ⊢
    linarith

private lemma list_size {C n Q E w : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n) (hQ : 1 ≤ Q) (hE : 0 ≤ E)
    (h : w ≤ 9*C*n*Q) : 1+w+1 ≤ (9*C+8+E)*(1+n)*Q := by
  have h₁ : 0 ≤ n*Q := by positivity
  have h₂ : 0 ≤ C*Q := by positivity
  have h₃ : 0 ≤ E*((1+n)*Q) := by positivity
  linarith

private lemma list_factor {C n Q R w : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n) (hQ : 1 ≤ Q) (hR : Q ≤ R)
    (h : w ≤ 9*C*n*Q) : 1+w+2+1 ≤ (9*C+4)*((1+n)*R) := by
  have h₁ : 0 ≤ n*Q := by positivity
  have h₂ : 0 ≤ C*Q := by positivity
  have h₃ : (9*C+4)*((1+n)*Q) ≤ (9*C+4)*((1+n)*R) := by gcongr
  linarith

/-- The total error of a list, with the constants collected. -/
private lemma list_error {Z C₁ M₀ n N W F Y : ℝ} {P ν : ℕ} (hZ : 0 < Z) (hC : 1 ≤ C₁) (hM : 0 ≤ M₀)
    (hn : 0 ≤ n) (hN : 1 ≤ N) (hW : W ≤ n*(9*N^2)) (hF₀ : 0 ≤ F)
    (hF : F ≤ Z*((9*C₁+4)*((1+n)*N^(P+3)))) (hY : Y ≤ (N^(ν+P+7))⁻¹) (hY₀ : 0 ≤ Y) :
    W*(n*(F*(M₀*(3*N))*Y)) ≤ 9*Z*(9*C₁+4)*(3*M₀)*(1+n)^4/N^ν := by
  have hN₀ : 0 < N := by linarith
  have h₀ : N^2*(n*(N^(P+3)*N))*(N^(ν+P+7))⁻¹ = n*(1/N^ν)*(1/N) := by
    rw [show ν+P+7 = ν+P+7 from rfl,pow_add,pow_add,pow_add]
    field_simp
  have h₁ : n*(1+n)*n ≤ (1+n)^4 := by
    nlinarith [mul_nonneg hn hn,mul_nonneg (mul_nonneg hn hn) hn,
      mul_nonneg (mul_nonneg hn hn) (mul_nonneg hn hn)]
  have h₂ : 1/N ≤ 1 := (div_le_one hN₀).mpr hN
  calc W*(n*(F*(M₀*(3*N))*Y))
      ≤ n*(9*N^2)*(n*(Z*((9*C₁+4)*((1+n)*N^(P+3)))*(M₀*(3*N))*(N^(ν+P+7))⁻¹)) := by gcongr
    _ = 9*Z*(9*C₁+4)*(3*M₀)*(n*(1+n))*(N^2*(n*(N^(P+3)*N))*(N^(ν+P+7))⁻¹) := by ring
    _ = 9*Z*(9*C₁+4)*(3*M₀)*(n*(1+n)*n)*(1/N^ν)*(1/N) := by rw [h₀]; ring
    _ ≤ 9*Z*(9*C₁+4)*(3*M₀)*(1+n)^4*(1/N^ν)*1 := by gcongr
    _ = _ := by ring

/-- **The vector of a list of rows is localized.** The rows have length at most `3N` and the
angles of their rapidities are at least `γ`. -/
theorem list_local (X : Rows hS D register hc g v) (hv : v ≠ 0) :
    ∃ (T : ℝ) (P : ℕ), ∀ ν : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N γ : ℝ, 2 ≤ N → 1/N ≤ γ → γ ≤ 1 →
      ∀ {ι : Type} (l : List ι) (a : ι → RowIndex d) (u : ι → ℝ),
        (∀ i ∈ l, Fusion.width (a i) ≤ 3*N ∧ γ ≤ angle (Fusion.width (a i)) (u i) ∧
          T ≤ Fusion.width (a i)*angle (Fusion.width (a i)) (u i)^18) →
        ∃ (r : ℕ) (w : Loc _), Supported w r ∧
          (r:ℝ)+1 ≤ C*(1+(l.length:ℝ))*(N^2*(1/γ)^P*Real.log N^2) ∧
          ‖wordSpin (fun i => (X.cut (a i) (u i)).T) (fun i => (X.cut (a i) (u i)).transported) l -
            g.form.embed w‖ ≤ C*(1+(l.length:ℝ))^4/N^ν := by
  obtain ⟨K,T,P,hK,hdecay⟩ := row_decay hS D hc 1
  refine ⟨T,P,fun ν => ?_⟩
  obtain ⟨M₀,hM₀⟩ : ∃ M₀, M₀ = Real.sqrt 2*Scatter.spinFactor d*‖S.V.act v‖ := ⟨_,rfl⟩
  have hM₁ : 0 ≤ M₀ := by rw [hM₀]; unfold Scatter.spinFactor; positivity
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 4*(g.margin:ℝ)+1+g.tailMass := ⟨_,rfl⟩
  have hZ₀ : 0 < Z := by rw [hZ]; have := g.tailMass_nonneg; positivity
  obtain ⟨μ,hμ⟩ : ∃ μ, μ = ν+P+7 := ⟨_,rfl⟩
  obtain ⟨C₁,hC₁,hscale⟩ := scale_exists hK P μ
  refine ⟨9*C₁+8+9*Z*(9*C₁+4)*(3*M₀),by positivity,fun N γ hN hγ hγ₁ ι l a u hrow => ?_⟩
  have hN₀ : 0 < N := by linarith
  have hN₁ : 1 ≤ N := by linarith
  have hγ₀ : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hγN : 1/γ ≤ N := by
    rw [div_le_iff₀ hγ₀]
    rwa [div_le_iff₀ hN₀,mul_comm] at hγ
  obtain ⟨U,hU,hU₂,hUc,hL⟩ := hscale N γ hN hγ hγ₁
  obtain ⟨L,hL'⟩ : ∃ L, L = bufferLength (K/γ^P) P μ U := ⟨_,rfl⟩
  rw [← hL'] at hL
  obtain ⟨c',hc'⟩ : ∃ c' : ι → ℕ, c' = fun i => span (a i)^2 := ⟨_,rfl⟩
  obtain ⟨W,hW⟩ : ∃ W, W = (l.map c').sum := ⟨_,rfl⟩
  obtain ⟨n',hn'⟩ : ∃ n' : ℝ, n' = l.length := ⟨_,rfl⟩
  have hn₀ : 0 ≤ n' := by rw [hn']; exact Nat.cast_nonneg _
  have hcost : (W:ℝ) ≤ n'*(9*N^2) := by
    rw [hW,hn']
    refine list_cost fun i hi => ?_
    have h₃ := (hrow i hi).1
    have h₄ : 0 ≤ Fusion.width (a i) := by unfold Fusion.width; positivity
    rw [hc']
    simp only
    rw [Nat.cast_pow,width_span]
    calc _ ≤ (3*N)^2 := pow_le_pow_left₀ h₄ h₃ 2
      _ = _ := by ring
  obtain ⟨ε,hε⟩ : ∃ ε, ε = g.packetFactor (1+W*L+2)*(M₀*(3*N))*((U:ℝ)^μ)⁻¹ := ⟨_,rfl⟩
  have hF₀ : 0 ≤ g.packetFactor (1+W*L+2) := zero_le_one.trans (g.packetFactor_ge _)
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have hstep : ∀ i ∈ l, g.LocalStep Set.univ (M₀*(3*N)) ε L W (c' i) (X.cut (a i) (u i)).T ∧
      g.PacketApprox Set.univ (M₀*(3*N)) ε L (c' i) (X.cut (a i) (u i)).transported := by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hrow i hi
    have hw₀ : 0 < Fusion.width (a i) := by unfold Fusion.width; positivity
    have hs : 1 ≤ span (a i) := Nat.succ_le_succ (Nat.zero_le _)
    have hd := decay_mono (hdecay (a i) (u i) h₃) (by
      have := angle_pos hw₀ (u i); positivity) hs
      (show K/angle (Fusion.width (a i)) (u i)^P ≤ K/γ^P by gcongr) le_rfl
    have hsU : span (a i)^2 ≤ U := by
      have h₄ : ((span (a i)^2:ℕ):ℝ) ≤ U := by
        rw [Nat.cast_pow,width_span]
        refine le_trans ?_ hU₂
        calc _ ≤ (3*N)^2 := pow_le_pow_left₀ hw₀.le h₁ 2
          _ = _ := by ring
      exact_mod_cast h₄
    have hQ : ‖(unitScale ((register (a i)).aux S hS (rank_bound (a i)))).act v‖ ≤ M₀*(3*N) := by
      refine (register_norm hS (register (a i)) v).trans ?_
      rw [← hM₀]
      exact mul_le_mul_of_nonneg_left h₁ hM₁
    have h₄ := GibbsLimit.row_approx (Rows.positive (hS:=hS) (D:=D) (hc:=hc) (g:=g) hv)
      (X.realizes (a i) (u i)) hd (by positivity) hs hsU hUc hQ μ W
    rw [← hL',← hε] at h₄
    rw [hc']
    exact h₄
  have hfin := (GibbsLimit.word_approx (l := l) (c := c') (U := W) (by positivity) hε₀
    (fun i hi => (hstep i hi).1) (fun i _ => (X.cut (a i) (u i)).contraction)
    (fun i _ => (X.cut (a i) (u i)).spatial) (fun i hi => (hstep i hi).2) hW.ge).close
  rw [← hW] at hfin
  obtain ⟨w,hw,herr⟩ := hfin
  have hlog : 0 ≤ Real.log N^2 := sq_nonneg _
  have hlog₁ : Real.log N^2 ≤ N := log_square hN₁
  have hlog₂ : 1/4 ≤ Real.log N^2 := by
    have h₁ := Real.log_le_log (by norm_num) hN
    have h₂ := Real.log_two_gt_d9
    have := pow_le_pow_left₀ (by norm_num) (show 1/2 ≤ Real.log N by linarith) 2
    linarith
  have hpow : 1 ≤ (1/γ)^P := one_le_pow₀ ((one_le_div hγ₀).mpr hγ₁)
  have hpow₂ : (1/γ)^P ≤ N^P := by gcongr
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = N^2*(1/γ)^P*Real.log N^2 := ⟨_,rfl⟩
  have hQ₀ : 1 ≤ Q := by
    have h₁ : 4 ≤ N^2 := by nlinarith
    have h₂ : 4 ≤ N^2*(1/γ)^P := by nlinarith
    rw [hQ]; nlinarith
  have hWL : (W:ℝ)*L ≤ 9*C₁*n'*Q := by
    calc _ ≤ n'*(9*N^2)*(C₁*(1/γ)^P*Real.log N^2) := by gcongr
      _ = _ := by rw [hQ]; ring
  have hextra : 0 ≤ 9*Z*(9*C₁+4)*(3*M₀) := by positivity
  refine ⟨1+W*L,w,hw.support,?_,herr.trans ?_⟩
  · rw [← hn',← hQ]
    push_cast
    exact list_size (by linarith) hn₀ hQ₀ hextra hWL
  · rw [← hn']
    have hUN : ((U:ℝ)^μ)⁻¹ ≤ (N^μ)⁻¹ := by gcongr
    have hQN : Q ≤ N^(P+3) := by
      rw [hQ]
      calc _ ≤ N^2*N^P*N := by gcongr
        _ = _ := by ring
    have hF : g.packetFactor (1+W*L+2) ≤ Z*((9*C₁+4)*((1+n')*N^(P+3))) := by
      refine (g.packetFactor_linear _).trans ?_
      rw [← hZ]
      refine mul_le_mul_of_nonneg_left ?_ hZ₀.le
      push_cast
      exact list_factor (by linarith) hn₀ hQ₀ hQN hWL
    have h₁ := list_error (ν := ν) hZ₀ hC₁ hM₁ hn₀ hN₁ hcost hF₀ hF
      (hUN.trans (le_of_eq (by rw [hμ]))) (by positivity)
    rw [hε]
    refine h₁.trans ?_
    gcongr
    linarith

end Kpz.ThermalPressure.Kernel
