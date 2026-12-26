import Kpz.ThermalCorrected.BlockBounds

/-!
# The waves of the spins that the words transport

A word of registers transports a sum of the spins of its single registers. Each of these spins is a wave whose thermal size is the square of the size of the register times the
square root of the number of cuts.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps row)
open Kpz.ThermalTransport.FiniteRow.SpinMoment (Strip spinCut register_wave)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β κ : ℝ} {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {f : Completion S}

omit [NeZero d] in
theorem conjugate_turn {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (U : unitary (Joint α d n)) (X : Joint α d n) : Window.conjugate U⁻¹ X = turnBy (U : Joint α d n)ᴴ X := by
  rw [Window.conjugate,turnBy,conjTranspose_conjTranspose]
  rw [inv_inv]
  rfl

omit [NeZero d] in
theorem carried_plane {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (U : unitary (Joint α d n)) (A : Joint α d n) (g : ℕ → Joint α d n) (k : ℝ) (N : ℕ) :
    FiniteRow.carried U (plane k N fun a => A+g a) (plane k N g) = plane k N fun a => A+g a-turnBy (U : Joint α d n)ᴴ (g a) := by
  rw [FiniteRow.carried,conjugate_turn]
  simp only [plane,turnBy_sum,← sum_sub_distrib,smul_sub]
  refine sum_congr rfl fun a _ => ?_
  rw [turnBy,turnBy,Matrix.mul_smul,Matrix.smul_mul]

/-- The transported spin of one register is the wave of the local spins at the cuts. -/
theorem registerWave_cut {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e n c N : ℕ} {g ε : ℝ} (P : RegisterRows R d e g) (i : ι) (H : Strip (P.steps i (n+1)) S e ε)
    (hc : e ≤ c) (hN : c+N+e ≤ n+1) {q : ℕ → Obs d (n+1)} (hq : ∀ a < N, q a = SpinMoment.spinOn S (n+1) 0 (c+a) 2) (k : ℝ) :
    registerWave P n q k N i = plane k N fun a => spinCut (P.steps i (n+1)) S e (c+a) := by
  rw [← FiniteRow.SpinMoment.Strip.carried_wave H (k:=k) (q:=fun a => siteHom _ _ (q a)) hc hN fun a ha => by rw [hq a ha],carried_plane]
  rfl

omit [NeZero d] in
/-- The norm of a wave. -/
theorem plane_norm {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (k : ℝ) (N : ℕ) {f : ℕ → Joint α d n} {B : ℝ} (h : ∀ a < N, ‖f a‖ ≤ B) : ‖plane k N f‖ ≤ N*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a ha => ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]))
  rw [norm_smul,norm_ph,one_mul]
  exact h a (mem_range.mp ha)

/-- The norm of the transported spin of one register. -/
theorem registerWave_norm {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e n c N : ℕ} {g : ℝ} (P : RegisterRows R d e g) (i : ι) (hs : 1 ≤ R.size i) (hN : c+N ≤ n+1)
    {q : ℕ → Obs d (n+1)} (hq : ∀ a < N, q a = SpinMoment.spinOn S (n+1) 0 (c+a) 2) (k : ℝ) : ‖registerWave P n q k N i‖ ≤ N*(R.size i+2*((n+1:ℕ)*‖S 2‖)) := by
  refine plane_norm k N fun a ha => ?_
  have h₁ : ‖q a‖ ≤ (n+1:ℕ)*‖S 2‖ := by
    rw [hq a ha]
    refine (SpinMoment.spinOn_norm 2).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast (by omega : c+a-0 ≤ n+1)
  have h₂ : ‖registerSpin R i‖ ≤ R.size i := by
    have h₀ : (1:ℝ) ≤ R.size i := by exact_mod_cast hs
    exact (Kpz.Yangian.Corrected.Symmetric.Pair.norm_spin _ 2).trans (by linarith)
  have h₃ : ‖turnBy (rowMatrix (P.steps i (n+1)) 0 (n+1))ᴴ (siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (q a))‖ ≤ ‖q a‖ := by
    rw [turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (rowMatrix_unit 0 (n+1)).1)]
    exact norm_siteHom _ _
  calc _ ≤ ‖auxHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (registerSpin R i)‖+‖siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (q a)‖+‖q a‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) h₃)
    _ ≤ R.size i+(n+1:ℕ)*‖S 2‖+(n+1:ℕ)*‖S 2‖ := add_le_add (add_le_add ((Kpz.Yangian.Corrected.Symmetric.Pair.norm_aux _).trans h₂) ((norm_siteHom _ _).trans h₁)) h₁
    _ = _ := by ring

/-- The thermal size of the spin that a word of registers transports. -/
theorem word_wave (hη : Isotropic η S) {μ : ℝ} (hμ : 0 ≤ μ) (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) (β : ℝ)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β) {e L₀ p : ℕ} (hp : 2 ≤ p) (hp₀ : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e) (hl' : 2*p*r ≤ e) (hL₀ : 2*e+1 ≤ L₀) (h' : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z : ℝ, 0 < z → z ≤ δ₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, ∃ s₀ : ℕ, ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι}
      (hR : ∀ i, Ready L₀ ((P₀.tagged κ).size L₀) b p (R.size i)) (hu : |z| ≤ 1/2) (ha : |z| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i), (∀ i, s₀ ≤ R.size i) →
      ∀ (n : ℕ) (V : Network HalfSpin.rows) {L : List (List ι)}, L.flatten.Nodup → ∀ (w : Word L) {c N : ℕ},
      (∀ i ∈ L.flatten, 2*R.size i ≤ c ∧ c+N+R.size i ≤ n+1 ∧ N ≤ 2^R.size i) → e ≤ c → c+N+e ≤ n+1 → (h'+2)*e ≤ n+1 → L.flatten.length*e ≤ n+1 →
      ∀ {τ : ι → ℝ} (E : RegisterEnds (patternRows R h hw hR hu ha hs hp₀ he hl' hL₀) η n τ μ),
      (∀ i a, Commute (E.enter i) (auxHom _ _ (Symmetric.spin (R.size i) a) +
        siteHom (SymIdx 2 (R.size i)) _ (∑ j : Fin (n+1), loc j (S a)))) →
      ∀ {δ : ℝ}, (∀ T : List ι, T.Nodup → (∀ i ∈ T, i ∈ L.flatten) → (patternRows R h hw hR hu ha hs hp₀ he hl' hL₀).load T ≤ 1 ∧
          RegisterEnds.stateError (η:=η) (P:=patternRows R h hw hR hu ha hs hp₀ he hl' hL₀) (n:=n)
            (τ:=τ) (μ:=μ) h' T ≤ δ ∧
          0 ≤ (T.map τ).sum ∧ (T.map τ).sum ≤ δ) →
        ‖auxHom Ω (Cfg d (n+1)) (R.arrange V L w)*E.incoming L.flatten-E.incoming (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d (n+1)) (R.arrange V L w)‖ ≤ δ →
        ∀ {X₀ : Joint Ω d (n+1)}, X₀ᴴ = X₀ → ‖X₀-E.incoming L.flatten‖ ≤ δ → ∀ {B : ℝ}, (∀ i ∈ L.flatten, N*(R.size i+2*((n+1:ℕ)*‖S 2‖)) ≤ B) → 2*|β| *(5*δ)*B^2 ≤ 1 →
        ∀ {q : ℕ → Obs d (n+1)}, (∀ a < N, q a = SpinMoment.spinOn S (n+1) 0 (c+a) 2) → ∀ k : ℝ,
          thermalNorm (siteHom _ _ (bondEnergy η univ)+X₀) β (plane k N (fun a => auxHom Ω (Cfg d (n+1)) (totalCharge R L.flatten)+siteHom Ω _ (q a))-
            turnBy (carry (patternRows R h hw hR hu ha hs hp₀ he hl' hL₀) V n L w)ᴴ
              (plane k N fun a => auxHom Ω (Cfg d (n+1)) (totalCharge R (Word.rest L w))+siteHom Ω _ (q a))) ≤
            ((Word.moved L w).map fun i => C*((R.size i:ℝ)^2*Real.sqrt N)+1).sum := by
  obtain ⟨δ₀,hδ₀,hr⟩ := register_wave hη (1+2*μ) h hw β hχ hp hl hL₀
  obtain ⟨c₀,hc₀,hsplit⟩ := split_thermal (d:=d) η hμ β h' e
  refine ⟨δ₀,hδ₀,fun z hz hz' => ?_⟩
  obtain ⟨C,hC,hr⟩ := hr z hz hz'
  refine ⟨c₀*C,by positivity,fun {b} => ?_⟩
  obtain ⟨s₁,hs₁⟩ := eventually_atTop.mp (hr (b:=b))
  refine ⟨max s₁ ⌈registerCost (P₀.tagged κ) L₀ p e⌉₊,?_⟩
  intro Ω ι _ _ _ R hR hu ha hs hs₀ n V L hL w c N hcut hec hcN hh' hLe τ E hspin δ hlist hsort X₀ hX hX' B hB hB' q hq k
  have hperm := Word.perm (L:=L) w
  have hmem (i) (hi : i ∈ Word.moved L w) : i ∈ L.flatten := hperm.mem_iff.mp (List.mem_append_right _ hi)
  have hmlen : (Word.moved L w).length*e ≤ n+1 := (Nat.mul_le_mul_right e (by rw [← hperm.length_eq,List.length_append]; exact Nat.le_add_left _ _)).trans hLe
  rw [word_spin hL w q k N]
  refine (hsplit E hL hperm (by omega) hh' hmlen hlist (fun i _ => ?_) (R.arrange_unit V hL w) hsort hX hX' (σ:=fun i => C*((R.size i:ℝ)^2*Real.sqrt N)) (B:=B) (fun i hi => ?_) hB' fun i hi => ?_).trans (le_of_eq ?_)
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (hs₀ i))
  · exact (registerWave_norm _ i (by have := hs i; omega) (by omega) hq k).trans (hB i (hmem i hi))
  · obtain ⟨h₁,h₂,h₃⟩ := hcut i (hmem i hi)
    have hY : EndTerm (e+1) (E.enter i) (1+2*μ) := by
      refine ⟨fun x hx => E.enter_sites i x ?_,E.enter_herm i,(E.enter_norm i).trans (add_le_add ?_ le_rfl)⟩
      · simp only [endSite,Bool.false_eq_true,ite_false] at hx
        rw [mem_between]
        omega
      · rw [div_le_one (by have := hs i; positivity)]
        exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (hs₀ i))
    have k₁ := hs₁ _ ((le_max_left _ _).trans (hs₀ i)) (hR i) hu ha h₁ h₂ h₃ k hY (hspin i)
    rw [registerWave_cut _ i (h.strip hw (hR i) e hu ha (hs i) hp₀ he hl' hL₀ (n+1)) hec hcN hq]
    rw [RegisterEnds.free_energy] at k₁
    exact k₁
  · simp only [mul_assoc]

end Kpz.ThermalCorrected
