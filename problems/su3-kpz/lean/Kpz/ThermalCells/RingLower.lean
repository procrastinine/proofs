import Kpz.ThermalCells.CellOverlap

/-!
# A lower bound for the integrated current of a packet

A conserved charge on the ring has a nonzero overlap with the product of a packet of
spins and the packet of the currents with the same amplitudes. If the dynamics
were less than diffusive for the current, this overlap would be too small. The
integrated current of a slowly varying packet is therefore at least diffusive,
up to two powers of the logarithm of the time. The comparison of the ring with
the infinite chain transfers the bound to the chain.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.ThermalTransport.Weighted
open scoped Topology InnerProductSpace Kronecker Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

/-- The size of the integrated current from the estimates for the overlap. -/
lemma overlap_numerics {C κ σ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A g x : ℝ, 0 ≤ A → 0 ≤ g → 0 ≤ x →
      n*(Real.log n)^34*g ≤ A →
      κ*A ≤ C*(Real.sqrt n*(⌈(Real.log n)^2⌉₊:ℝ)^3*g + (n:ℝ)^2*σ^⌈(Real.log n)^2⌉₊*A) +
        C*(Real.sqrt n*Real.log n)*((Real.log n)^15*Real.sqrt (g*A) + Real.sqrt A*x/n) + C*A/n →
      c*(Real.sqrt n*Real.sqrt A/Real.log n) ≤ x := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun x : ℝ => Real.exp (x*(2+Real.log σ*x))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h₁ : Tendsto (fun x : ℝ => Real.log σ*x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (Real.log_neg hσ hσ')
    exact tendsto_id.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ _ h₁)
  obtain ⟨e,he⟩ : ∃ e, e = κ/(8*C) := ⟨_,rfl⟩
  have he₀ : 0 < e := by rw [he]; positivity
  have heC : C*e = κ/8 := by rw [he]; field_simp
  refine ⟨κ/(2*C),by positivity,?_⟩
  filter_upwards [hl.eventually_ge_atTop (max 2 (1/e)),(hd.comp hl).eventually_lt_const he₀,
    eventually_ge_atTop ⌈1/e⌉₊,eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ A g x hA hg hx hgA h
  obtain ⟨y,hy⟩ : ∃ y, y = Real.log n := ⟨_,rfl⟩
  rw [← hy] at h₁ hgA h
  have hy₂ : 2 ≤ y := (le_max_left _ _).trans h₁
  have hy₃ : 1/e ≤ y := (le_max_right _ _).trans h₁
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₄
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast h₄
  have hyn : Real.exp y = n := by rw [hy]; exact Real.exp_log hn₀
  obtain ⟨s,hs⟩ : ∃ s, s = Real.sqrt n := ⟨_,rfl⟩
  have hs₂ : s^2 = n := by rw [hs]; exact Real.sq_sqrt hn₀.le
  have hs₁ : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hn₁
  obtain ⟨a,ha⟩ : ∃ a, a = Real.sqrt A := ⟨_,rfl⟩
  have ha₂ : a^2 = A := by rw [ha]; exact Real.sq_sqrt hA
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨R,hR⟩ : ∃ R, R = ⌈y^2⌉₊ := ⟨_,rfl⟩
  have hR₁ : y^2 ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hR₂ : (R:ℝ) ≤ 2*y^2 := by
    have := (Nat.ceil_lt_add_one (sq_nonneg y)).le
    rw [← hR] at this
    nlinarith
  rw [← hR,← hs,← ha] at h
  have t₁ : s*(R:ℝ)^3*g ≤ e*A := by
    have h₅ : (R:ℝ)^3 ≤ 8*y^6 := by
      calc _ ≤ (2*y^2)^3 := pow_le_pow_left₀ (by positivity) hR₂ 3
        _ = _ := by ring
    have h₆ : 1 ≤ e*y := by rw [div_le_iff₀ he₀] at hy₃; linarith
    have h₇ : 8*y^6 ≤ e*y^34 := by
      have h₈ : (8:ℝ) ≤ y^27 := by
        calc (8:ℝ) = 2^3 := by norm_num
          _ ≤ y^3 := pow_le_pow_left₀ (by norm_num) hy₂ 3
          _ ≤ y^27 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 8*y^6 ≤ y^27*y^6 := by gcongr
        _ ≤ (e*y)*(y^27*y^6) := le_mul_of_one_le_left (by positivity) h₆
        _ = _ := by ring
    have h₉ : s ≤ n := by rw [← hs₂]; nlinarith
    calc s*(R:ℝ)^3*g ≤ n*(e*y^34)*g := by gcongr; exact h₅.trans h₇
      _ = e*(n*y^34*g) := by ring
      _ ≤ _ := by gcongr
  have t₂ : (n:ℝ)^2*σ^R*A ≤ e*A := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h₂.le) hA
    have h₅ : σ^R = Real.exp (Real.log σ*R) := by
      rw [mul_comm,Real.exp_nat_mul,Real.exp_log hσ]
    rw [h₅,← hyn,← Real.exp_nat_mul,← Real.exp_add]
    simp only [Function.comp_apply,← hy]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonpos_left hR₁ (Real.log_neg hσ hσ').le
    push_cast
    nlinarith
  have t₃ : s*y*(y^15*Real.sqrt (g*A)) ≤ e*A := by
    have h₅ : 1 ≤ e*y := by rw [div_le_iff₀ he₀] at hy₃; linarith
    have h₆ : (s*y^17*Real.sqrt (g*A))^2 ≤ A^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hg hA),hs₂]
      calc _ = n*y^34*g*A := by ring
        _ ≤ A*A := mul_le_mul_of_nonneg_right hgA hA
        _ = _ := by ring
    have h₇ := (sq_le_sq₀ (by positivity) hA).mp h₆
    calc _ ≤ (e*y)*(s*y*(y^15*Real.sqrt (g*A))) := le_mul_of_one_le_left (by positivity) h₅
      _ = e*(s*y^17*Real.sqrt (g*A)) := by ring
      _ ≤ _ := by gcongr
  have t₄ : A/n ≤ e*A := by
    have h₅ : 1/e ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h₃)
    rw [div_le_iff₀ he₀] at h₅
    rw [div_le_iff₀ hn₀]
    nlinarith
  have t₅ : κ*A ≤ 2*(C*(s*y*(a*x/n))) := by
    have : C*(s*(R:ℝ)^3*g + (n:ℝ)^2*σ^R*A) + C*(s*y)*(y^15*Real.sqrt (g*A) + a*x/n) + C*A/n ≤
        4*(C*e)*A + C*(s*y*(a*x/n)) := by
      have := mul_le_mul_of_nonneg_left t₁ hC.le
      have := mul_le_mul_of_nonneg_left t₂ hC.le
      have := mul_le_mul_of_nonneg_left t₃ hC.le
      have := mul_le_mul_of_nonneg_left t₄ hC.le
      have h₅ : C*A/n = C*(A/n) := mul_div_assoc _ _ _
      rw [h₅]
      linarith
    rw [heC] at this
    linarith
  rcases ha₀.eq_or_lt with ha' | ha'
  · rw [← hs,← ha,← ha']; simpa using hx
  rw [← hs,← ha,← hy]
  have h₅ : κ*a*(s*a) ≤ 2*C*y*x*a := by
    have h₆ : s*y*(a*x/n) = y*a*x/s := by rw [← hs₂]; field_simp
    rw [h₆,← ha₂] at t₅
    have h₇ : 2*(C*(y*a*x/s)) = 2*C*y*x*a/s := by ring
    rw [h₇,le_div_iff₀ (by linarith)] at t₅
    linarith
  have h₆ : κ*(s*a) ≤ 2*C*y*x := by
    refine le_of_mul_le_mul_right ?_ ha'
    linarith
  have hy₀ : 0 < y := by linarith
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith

variable {d n : ℕ} [NeZero d] {β : ℝ}

omit [NeZero d] in
lemma ringPacket_le [NeZero n] (hL : 4 ≤ n) (Y : Two d) (φ : Fin n → ℝ) :
    ‖ringPacket hL Y φ‖ ≤ (∑ x, |φ x|)*‖Y‖ := by
  rw [ringPacket,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (link_le hL Y x) (abs_nonneg _)

/-- The overlap of two packets on the ring with a conserved charge is small if the packet of spins
and the integrated current are diffusive and the integrated current at the final time is small. -/
lemma ring_upper {K : ℝ} (hK : 0 ≤ K) (hβ : |β| ≤ K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n)
    {h k : Two d}, hᴴ = h → kᴴ = k → ‖h‖ ≤ K → ‖k‖ ≤ K → 1 ≤ K →
    Commute (hamiltonian hL h) (hamiltonian hL k) →
    ∀ (P J : ChainOp d n) {b b' τ T : ℝ}, Pᴴ = P → 0 ≤ b → 1 ≤ τ → τ ≤ 2 → ∀ {N : ℕ}, T = τ*2^N →
    (∀ u ∈ Set.Icc (0:ℝ) T, ‖motion (hamiltonian hL h) u (perSite (hamiltonian hL h) β 1 P) -
      perSite (hamiltonian hL h) β 1 P‖^2 ≤ b*(1+u)) →
    (∀ u ∈ Set.Icc (1:ℝ) T, ‖Scale.orbit (motion (hamiltonian hL h)) u
      (perSite (hamiltonian hL h) β 1 J)‖^2 ≤ b'*u) →
    ‖perSite (hamiltonian hL h) β 1 J‖^2 ≤ b' →
    ‖connected (hamiltonian hL h) β (hamiltonian hL k) (P*J)‖ ≤
      12*(Real.sqrt n*Real.log n)*((N+1)*(2*Real.sqrt (2*b*b')) +
        ‖perSite (hamiltonian hL h) β 1 P‖*(‖Scale.orbit (motion (hamiltonian hL h)) T
          (perSite (hamiltonian hL h) β 1 J)‖/T)) + ‖P*J‖*(4*Real.exp (B/2)/(n:ℝ)^2) := by
  obtain ⟨B,hB,hvar⟩ := uniform_tilt d hK
  refine ⟨B,hB,?_⟩
  intro n _ hL h k hh hk hhK hkK hK₁ hcomm P J b b' τ T hP hb hτ hτ' N hT hq hw hw₀
  obtain ⟨H,hH⟩ : ∃ H, H = hamiltonian hL h := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X, X = hamiltonian hL k := ⟨_,rfl⟩
  have hHs : Hᴴ = H := by rw [hH]; exact hamiltonian_star hL hh
  have hXs : Xᴴ = X := by rw [hX]; exact hamiltonian_star hL hk
  have hc : Commute H X := by rw [hH,hX]; exact hcomm
  have hvar' (s : ℝ) (hs : |s| ≤ 1) : |(connected (tilt H β X s) 1 X X).re| ≤ B*n := by
    refine hvar hL hh hk hhK hkK (Equiv.refl _) ?_ ?_ hβ hs
    · rw [hH]; rfl
    · rw [hX]; rfl
  rw [← hH] at hq hw hw₀ ⊢
  rw [← hX]
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = ThermalState.centered H β X := ⟨_,rfl⟩
  have hZs : Zᴴ = Z := by
    rw [hZ,ThermalState.centered,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      ThermalTransport.gibbs_star _ _ _ hHs,hXs,conjTranspose_one]
  have hZc : Commute H Z := by
    rw [hZ]; exact hc.sub_right ((Commute.one_right _).smul_right _)
  have hZ₀ : gibbs H β Z = 0 := by
    have h₁ := gibbs_centered_mul H X 1 β
    rw [mul_one,← hZ] at h₁
    rw [h₁,connected,mul_one,gibbs_one _ _ hHs,mul_one,sub_self]
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0:ℝ) < n := by linarith
  have hs₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn₁
  have hs₂ : Real.sqrt n^2 = n := Real.sq_sqrt hn₀.le
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have h₁ := Clip.overlap_split hHs hZs hZc (by rw [hZ₀]; rfl)
    (Λ := 12*(Real.sqrt n*Real.log n)) (r := 1/(2*Real.sqrt n)) (B := B*n) (by positivity)
    (by positivity) (fun s hs => ?_) P J hb hτ hτ' hT hq hw hw₀
  · have h₂ : gibbs H β (Pᴴ*J*Z) = connected H β X (P*J) := by
      rw [← gibbs_centered_mul,← hZ,hP,gibbs_cycle _ _ _ _ hZc]
    rw [h₂,hP] at h₁
    refine h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    have h₃ : (4*(B*n)*(1/(2*Real.sqrt n))^2 - 1/(2*Real.sqrt n)*
        (12*(Real.sqrt n*Real.log n)))/2 = B/2 - 3*Real.log n := by
      rw [div_pow,mul_pow,hs₂]
      field_simp
      ring
    have h₄ : Real.exp (3*Real.log n) = (n:ℝ)^3 := by
      rw [show 3*Real.log n = ((3:ℕ):ℝ)*Real.log n by norm_num,Real.exp_nat_mul,Real.exp_log hn₀]
    rw [h₃,Real.exp_sub,h₄]
    have h₅ : 2/(1/(2*Real.sqrt n)) = 4*Real.sqrt n := by field_simp; ring
    rw [h₅,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₆ : Real.sqrt n ≤ n := by nlinarith
    calc _ = 4*Real.exp (B/2)*(n:ℝ)^2*Real.sqrt n := by ring
      _ ≤ 4*Real.exp (B/2)*(n:ℝ)^2*n := by gcongr
      _ = _ := by ring
  · have h₃ : connected (tilt H β Z s) 1 Z Z = connected (tilt H β X s) 1 X X := by
      rw [hZ]; exact tilt_center _ _ _ hHs hXs s
    rw [h₃]
    refine hvar' s ?_
    have h₂ : 2*(1/(2*Real.sqrt n)) = 1/Real.sqrt n := by field_simp
    rw [h₂] at hs
    refine (abs_le.mpr ⟨hs.1,hs.2⟩).trans ?_
    rw [div_le_one (by linarith)]
    exact hs₁

/-- The integrated current of a packet on the ring is diffusive if the variance on the infinite
chain is diffusive at every momentum. -/
lemma ring_orbit {h : Two d} (hh : hᴴ = h) (G : GibbsLimit (openBond hh) β) {W : Two d}
    (hW : Wᴴ = W) (A : Charge G.equilibrium) (hA : A.j = G.form.embed (bondDensity W)) {K : ℝ}
    (hK : 0 ≤ K) (hvar : ∀ k u : ℝ, 0 ≤ u →
      A.spectrum.variance k u ≤ K*((1+u)*(1+Real.log (1+u))^14)) :
    ∃ v ρ C : ℝ, 1 ≤ v ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), 64 ≤ n →
      gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0 →
      ∀ ψ : Fin n → ℝ, (∀ x, ψ x ≠ 0 → 2*x.val < n) → ∀ {u : ℝ}, 0 ≤ u → v*u ≤ n →
        ‖Scale.orbit (motion (hamiltonian hL h)) u
            (perSite (hamiltonian hL h) β 1 (ringPacket hL W ψ))‖^2 ≤
          C*(Real.log n)^14*(∑ x, ψ x^2)*(1+u) ∧
        ‖Scale.orbit (motion (hamiltonian hL h)) u
            (perSite (hamiltonian hL h) β 1 (ringPacket hL W ψ))‖^2 ≤
          ‖Scale.orbit G.equilibrium.U u (G.equilibrium.packetSum (fun x : Fin n => (x.val:ℤ)) ψ
            A.j)‖^2 + C*((n:ℝ)^3*ρ^n)*∑ x, ψ x^2 := by
  obtain ⟨v,ρ,C,hv,hρ,hρ',hC,hcomp⟩ := ringPacket_compare hh G hW
  obtain ⟨S,hS⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ.le hρ').bddAbove_range
  have hS' (n : ℕ) : (n:ℝ)^2*ρ^n ≤ S := hS ⟨n,rfl⟩
  have hS₀ : 0 ≤ S := by simpa using hS' 0
  have hχ := A.correlation.χ_pos
  refine ⟨max v 1,ρ,A.correlation.χ*K*3^14 + C*S + C,le_max_right _ _,hρ,hρ',by positivity,?_⟩
  intro n _ hL hn hz ψ hψ u hu hvu
  have hn₁ : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hu₁ : u ≤ n := by
    refine le_trans ?_ hvu
    exact le_mul_of_one_le_left hu (le_max_right _ _)
  have hu₂ : v*u ≤ n := (mul_le_mul_of_nonneg_right (le_max_left _ _) hu).trans hvu
  obtain ⟨a,ha⟩ : ∃ a, a = ∑ x, ψ x^2 := ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := (abs_le.mp (hcomp hL hn hz ψ hψ hu hu₂)).2
  rw [← hA,← ha] at h₁
  rw [← ha]
  have hy : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn₀]
    linarith [Real.exp_one_lt_d9]
  constructor
  · have h₂ := A.packet_upper (fun x : Fin n => (x.val:ℤ)) ψ (t := u)
      (V := K*((1+u)*(3^14*(Real.log n)^14))) (fun x y h => Fin.ext (by simpa using h)) hu
      (fun k => (hvar k u hu).trans ?_)
    · rw [← ha] at h₂
      have h₃ : C*n*ρ^n*u^2*a ≤ C*S*((Real.log n)^14*((1+u)*a)) := by
        calc C*n*ρ^n*u^2*a = C*(ρ^n*a)*(n*(u*u)) := by ring
          _ ≤ C*(ρ^n*a)*(n*(n*(1+u))) := by gcongr; linarith
          _ = C*((n:ℝ)^2*ρ^n)*((1+u)*a) := by ring
          _ ≤ C*S*((1+u)*a) := by gcongr; exact hS' n
          _ ≤ C*S*((Real.log n)^14*((1+u)*a)) := mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hy)) (by positivity)
      have h₄ : 0 ≤ C*((Real.log n)^14*((1+u)*a)) := by positivity
      calc _ ≤ A.correlation.χ*(K*((1+u)*(3^14*(Real.log n)^14)))*a +
            C*S*((Real.log n)^14*((1+u)*a)) := by linarith
        _ ≤ A.correlation.χ*(K*((1+u)*(3^14*(Real.log n)^14)))*a +
            C*S*((Real.log n)^14*((1+u)*a)) + C*((Real.log n)^14*((1+u)*a)) := by linarith
        _ = _ := by ring
    · have h₅ : 1+Real.log (1+u) ≤ 3*Real.log n := by
        have h₆ : Real.log (1+u) ≤ Real.log (n^2) := by
          refine Real.log_le_log (by linarith) ?_
          nlinarith
        rw [Real.log_pow] at h₆
        push_cast at h₆
        linarith
      rw [← mul_pow]
      have : 0 ≤ 1+Real.log (1+u) := by linarith [Real.log_nonneg (by linarith : 1 ≤ 1+u)]
      gcongr
  · have h₃ : C*n*ρ^n*u^2*a ≤ C*((n:ℝ)^3*ρ^n)*a := by
      calc _ ≤ C*n*ρ^n*n^2*a := by gcongr
        _ = _ := by ring
    have h₄ : 0 ≤ (A.correlation.χ*K*3^14 + C*S)*((n:ℝ)^3*ρ^n)*a := by positivity
    have h₅ : (A.correlation.χ*K*3^14 + C*S + C)*((n:ℝ)^3*ρ^n)*a =
        (A.correlation.χ*K*3^14 + C*S)*((n:ℝ)^3*ρ^n)*a + C*((n:ℝ)^3*ρ^n)*a := by ring
    rw [h₅]
    linarith

/-- Every time from one on is a power of two times a number between one and two. -/
lemma dyadic_time {T : ℝ} (hT : 1 ≤ T) : ∃ (N : ℕ) (τ : ℝ), 1 ≤ τ ∧ τ ≤ 2 ∧ T = τ*2^N := by
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near hT one_lt_two
  refine ⟨N,T/2^N,?_,?_,?_⟩
  · rwa [le_div_iff₀ (by positivity),one_mul]
  · rw [div_le_iff₀ (by positivity)]
    rw [pow_succ] at hN'
    linarith
  · field_simp

/-- The estimates for the overlap in terms of the size of the ring. -/
lemma upper_collect {n y N g a x T S M v D C₁ C₂ B K e : ℝ} (hn : 1 ≤ n) (hy : 1 ≤ y)
    (hN : N ≤ 2*y) (hx : 0 ≤ x) (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hC₂ : 0 ≤ C₂) (hT : 0 < T) (hTn : n ≤ 2*v*T) (hS : S^2 ≤ C₁*a) (hC₁ : 0 ≤ C₁)
    (hM : M ≤ n*a*(K*K)) (he : 0 ≤ e) (hB : B ≤ 12*(Real.sqrt n*y)*((N+1)*(2*Real.sqrt
      (2*(D*y^14*g)*((2*D+C₂)*y^14*a))) + S*(x/T)) + M*(e/n^2)) :
    B ≤ (72*Real.sqrt (2*D*(2*D+C₂)) + 24*v*Real.sqrt C₁)*(Real.sqrt n*y)*
      (y^15*Real.sqrt (g*a) + Real.sqrt a*x/n) + K*K*e*a/n := by
  have hn₀ : 0 < n := by linarith
  have h₁ : Real.sqrt (2*(D*y^14*g)*((2*D+C₂)*y^14*a)) =
      Real.sqrt (2*D*(2*D+C₂))*(y^14*Real.sqrt (g*a)) := by
    rw [show 2*(D*y^14*g)*((2*D+C₂)*y^14*a) = (2*D*(2*D+C₂))*((y^14)^2*(g*a)) by ring,
      Real.sqrt_mul (x := 2*D*(2*D+C₂)) (by positivity),
      Real.sqrt_mul (x := (y^14)^2) (by positivity),Real.sqrt_sq (by positivity)]
  have h₂ : S ≤ Real.sqrt C₁*Real.sqrt a := by
    rw [← Real.sqrt_mul hC₁]
    exact Real.le_sqrt_of_sq_le hS
  have h₃ : x/T ≤ 2*v*(x/n) := by
    rw [div_le_iff₀ hT,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hn₀]
    nlinarith
  have h₄ : M*(e/n^2) ≤ K*K*e*a/n := by
    calc _ ≤ n*a*(K*K)*(e/n^2) := by gcongr
      _ = _ := by field_simp
  obtain ⟨E,hE⟩ : ∃ E, E = Real.sqrt (2*D*(2*D+C₂)) := ⟨_,rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  rw [h₁,← hE] at hB
  rw [← hE]
  have h₅ : (N+1)*(2*(E*(y^14*Real.sqrt (g*a)))) ≤ 6*E*(y^15*Real.sqrt (g*a)) := by
    calc _ ≤ (3*y)*(2*(E*(y^14*Real.sqrt (g*a)))) := by gcongr; linarith
      _ = _ := by ring
  have h₆ : S*(x/T) ≤ 2*v*Real.sqrt C₁*(Real.sqrt a*x/n) := by
    calc _ ≤ (Real.sqrt C₁*Real.sqrt a)*(2*v*(x/n)) := by gcongr
      _ = _ := by ring
  refine hB.trans (add_le_add ?_ h₄)
  have h₇ : 0 ≤ E*(Real.sqrt a*x/n) := by positivity
  have h₈ : 0 ≤ 2*v*Real.sqrt C₁*(y^15*Real.sqrt (g*a)) := by positivity
  calc _ ≤ 12*(Real.sqrt n*y)*(6*E*(y^15*Real.sqrt (g*a)) + 2*v*Real.sqrt C₁*(Real.sqrt a*x/n)) := by
        gcongr
    _ ≤ 12*(Real.sqrt n*y)*((6*E + 2*v*Real.sqrt C₁)*(y^15*Real.sqrt (g*a) + Real.sqrt a*x/n)) := by
        gcongr
        linarith
    _ = _ := by ring

lemma overlap_collect {Z Z' : ℂ} {a t₁ t₂ t₃ C₃ F e : ℝ} (ha : 0 ≤ a) (hC₃ : 0 ≤ C₃) (hF : 0 ≤ F)
    (he : 0 ≤ e) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (h₂ : ‖Z'‖ ≤ F*t₂ + e*t₃)
    (h₃ : ‖Z' - Z*(a:ℂ)‖ ≤ C₃*t₁) :
    ‖Z‖*a ≤ (C₃+F+e)*t₁ + (C₃+F+e)*t₂ + (C₃+F+e)*t₃ := by
  have h₅ : ‖Z‖*a ≤ ‖Z'‖ + ‖Z' - Z*(a:ℂ)‖ := by
    have h₆ : ‖Z*(a:ℂ)‖ = ‖Z‖*a := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    rw [← h₆]
    exact norm_le_norm_add_norm_sub _ _
  nlinarith [mul_nonneg hC₃ ht₂,mul_nonneg hC₃ ht₃,mul_nonneg hF ht₁,mul_nonneg hF ht₃,
    mul_nonneg he ht₁,mul_nonneg he ht₂]

/-- The support of the discrete derivative of the amplitudes. -/
lemma derivative_support [NeZero n] {φ : Fin n → ℝ}
    (hφ : ∀ x, φ x ≠ 0 → 0 < x.val ∧ 2*x.val < n) (x : Fin n) (hx : φ (x+1) - φ x ≠ 0) :
    2*x.val < n := by
  by_cases h₁ : φ x = 0
  · rw [h₁,sub_zero] at hx
    have h₂ := hφ _ hx
    have h₃ : (x+1).val = (x.val+1) % n := by
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    rcases Nat.lt_or_ge (x.val+1) n with h₄ | h₄
    · rw [Nat.mod_eq_of_lt h₄] at h₃; omega
    · have h₅ : x.val+1 = n := by omega
      rw [h₅,Nat.mod_self] at h₃; omega
  · exact (hφ x h₁).2

set_option maxHeartbeats 1000000 in
/-- The overlap on the ring in terms of the integrated current of a packet. -/
lemma ring_estimate {h k : Two d} (hh : hᴴ = h) (hk : kᴴ = k)
    (hcomm : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), Commute (hamiltonian hL h) (hamiltonian hL k))
    {q : One d} (hq : qᴴ = q) (hcons : Commute h (total q)) {Y W : Two d}
    (hYe : Y = q ⊗ₖ (1 : One d)) (hWe : W = FiniteRow.density (openBond hh) q)
    (hs : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n),
      gibbs (hamiltonian hL h) β (hamiltonian hL Y) = 0)
    (hj : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0)
    (G : GibbsLimit (openBond hh) β) (A : Charge G.equilibrium)
    (hA : A.j = G.form.embed (bondDensity W)) {K : ℝ}
    (hK : 0 ≤ K) (hvar : ∀ k u : ℝ, 0 ≤ u →
      A.spectrum.variance k u ≤ K*((1+u)*(1+Real.log (1+u))^14)) :
    ∃ v ρ σ D C : ℝ, 1 ≤ v ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < D ∧ 0 < C ∧
      ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), 64 ≤ n → ∀ T : ℝ, 1 ≤ T → v*T ≤ n → n ≤ 2*v*T →
      ∀ φ : Fin n → ℝ, (∀ x, φ x ≠ 0 → 0 < x.val ∧ 2*x.val < n) → ∀ a g : ℝ, a = ∑ x, φ x^2 →
      g = Packet.gap φ 1 → ∃ x : ℝ, 0 ≤ x ∧
        ‖connected (hamiltonian hL h) β (hamiltonian hL k)
          (hamiltonian hL Y*hamiltonian hL W)/n‖*a ≤
          C*(Real.sqrt n*(⌈(Real.log n)^2⌉₊:ℝ)^3*g + (n:ℝ)^2*σ^⌈(Real.log n)^2⌉₊*a) +
          C*((Real.sqrt n*Real.log n)*((Real.log n)^15*Real.sqrt (g*a) + Real.sqrt a*x/n)) +
            C*(a/n) ∧
        x^2 ≤ ‖Scale.orbit G.equilibrium.U T
          (G.equilibrium.packetSum (fun x : Fin n => (x.val:ℤ)) φ A.j)‖^2 +
            D*((n:ℝ)^3*ρ^n)*a := by
  have hW : Wᴴ = W := by rw [hWe]; exact FiniteRow.density_star _ hq
  have hY : Yᴴ = Y := by rw [hYe,conjTranspose_kronecker,hq,conjTranspose_one]
  obtain ⟨v,ρ,D,hv,hρ,hρ',hD,horb⟩ := ring_orbit hh G hW A hA hK hvar
  obtain ⟨C₁,hC₁,hnY⟩ := ringPacket_norm hh G hY
  obtain ⟨C₂,hC₂,hnW⟩ := ringPacket_norm hh G hW
  obtain ⟨K',hK'⟩ : ∃ K' : ℝ, K' = 1+‖h‖+‖k‖+‖Y‖+‖W‖+|β| := ⟨_,rfl⟩
  have hhK : ‖h‖ ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W,abs_nonneg β]
  have hkK : ‖k‖ ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W,abs_nonneg β]
  have hYK : ‖Y‖ ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W,abs_nonneg β]
  have hWK : ‖W‖ ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W,abs_nonneg β]
  have hK₁ : 1 ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W,abs_nonneg β]
  have hβK : |β| ≤ K' := by rw [hK']; linarith [norm_nonneg h,norm_nonneg k,norm_nonneg Y,norm_nonneg W]
  obtain ⟨C₃,σ,hC₃,hσ,hσ',hring⟩ := ring_overlap d hK₁ hβK
  obtain ⟨B,hB,hup⟩ := ring_upper (d := d) (zero_le_one.trans hK₁) hβK
  obtain ⟨F,hF⟩ : ∃ F, F = 72*Real.sqrt (2*D*(2*D+C₂)) + 24*v*Real.sqrt C₁ := ⟨_,rfl⟩
  have hF₀ : 0 ≤ F := by rw [hF]; positivity
  have hK₀ : 0 < K' := by linarith
  refine ⟨v,ρ,σ,D,C₃ + F + K'*K'*(4*Real.exp (B/2)),hv,hρ,hρ',hσ,hσ',hD,by positivity,?_⟩
  intro n _ hL hn T hT hvT hTn φ hφ a g ha hg
  have hn₁ : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hTn' : T ≤ n := (le_mul_of_one_le_left (by linarith) hv).trans hvT
  obtain ⟨y,hy⟩ : ∃ y, y = Real.log n := ⟨_,rfl⟩
  have hy₂ : 2 ≤ y := by
    rw [hy,Real.le_log_iff_exp_le hn₀,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hR : 4 ≤ ⌈y^2⌉₊ := by
    have h₄ : ((4:ℕ):ℝ) ≤ ⌈y^2⌉₊ := le_trans (by push_cast; nlinarith) (Nat.le_ceil _)
    exact_mod_cast h₄
  have ha₀ : 0 ≤ a := by rw [ha]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hg₀ : 0 ≤ g := by rw [hg]; exact Packet.gap_nonneg _ _
  have hφ' (x : Fin n) (hx : φ x ≠ 0) : 2*x.val < n := (hφ x hx).2
  have hdφ := derivative_support hφ
  obtain ⟨x,hx⟩ : ∃ x, x = ‖Scale.orbit (motion (hamiltonian hL h)) T
    (perSite (hamiltonian hL h) β 1 (ringPacket hL W φ))‖ := ⟨_,rfl⟩
  have hx₀ : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  obtain ⟨N,τ,hτ,hτ',hN⟩ := dyadic_time hT
  have hN₂ : (N:ℝ) ≤ 2*y := by
    have h₁ : (2:ℝ)^N ≤ n := by
      refine le_trans ?_ hTn'
      rw [hN]
      exact le_mul_of_one_le_left (by positivity) hτ
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow,← hy] at h₂
    nlinarith [Real.log_two_gt_d9,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hu (u : ℝ) (hu : u ≤ T) : v*u ≤ n := (mul_le_mul_of_nonneg_left hu (by linarith)).trans hvT
  have hq₁ (u : ℝ) (hu' : u ∈ Set.Icc (0:ℝ) T) :
      ‖motion (hamiltonian hL h) u (perSite (hamiltonian hL h) β 1 (ringPacket hL Y φ)) -
        perSite (hamiltonian hL h) β 1 (ringPacket hL Y φ)‖^2 ≤ D*y^14*g*(1+u) := by
    have h₁ := ringPacket_change (β := β) hL hh hcons φ u
    rw [← hYe,← hWe] at h₁
    rw [h₁,hy,hg]
    exact (horb hL hn (hj hL) (fun x => φ (x+1) - φ x) hdφ hu'.1 (hu u hu'.2)).1
  have hw₁ (u : ℝ) (hu' : u ∈ Set.Icc (1:ℝ) T) : ‖Scale.orbit (motion (hamiltonian hL h)) u
      (perSite (hamiltonian hL h) β 1 (ringPacket hL W φ))‖^2 ≤ (2*D+C₂)*y^14*a*u := by
    have hu₁ := hu'.1
    have h₂ := (horb hL hn (hj hL) φ hφ' (by linarith) (hu u hu'.2)).1
    rw [← hy,← ha] at h₂
    refine h₂.trans ?_
    have h₃ : 0 ≤ D*y^14*a := by positivity
    have h₄ : 0 ≤ C₂*y^14*a*u := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hu₁ h₃]
  have hw₂ : ‖perSite (hamiltonian hL h) β 1 (ringPacket hL W φ)‖^2 ≤ (2*D+C₂)*y^14*a := by
    refine (hnW hL hn (hj hL) φ hφ').trans ?_
    rw [← ha]
    have h₃ : 1 ≤ y^14 := one_le_pow₀ (by linarith)
    calc C₂*a ≤ (2*D+C₂)*1*a := by nlinarith
      _ ≤ _ := by gcongr
  have hU := hup hL hh hk hhK hkK hK₁ (hcomm hL) (ringPacket hL Y φ) (ringPacket hL W φ)
    (ringPacket_star hL hY φ) (by positivity) hτ hτ' hN hq₁ hw₁ hw₂
  rw [← hx,← hy] at hU
  have h₁ : ‖ringPacket hL Y φ*ringPacket hL W φ‖ ≤ n*a*(K'*K') := by
    refine (norm_mul_le _ _).trans ?_
    have h₂ : 0 ≤ ∑ x, |φ x| := sum_nonneg fun _ _ => abs_nonneg _
    calc _ ≤ ((∑ x, |φ x|)*K')*((∑ x, |φ x|)*K') :=
          mul_le_mul ((ringPacket_le hL Y φ).trans (mul_le_mul_of_nonneg_left hYK h₂))
            ((ringPacket_le hL W φ).trans (mul_le_mul_of_nonneg_left hWK h₂))
            (norm_nonneg _) (by positivity)
      _ = (∑ x, |φ x|)^2*(K'*K') := by ring
      _ ≤ _ := by
        rw [ha]
        exact mul_le_mul_of_nonneg_right (sum_abs_sq φ) (by positivity)
  have hS := hnY hL hn (hs hL) φ hφ'
  rw [← ha] at hS
  have h₂ := upper_collect (by linarith) (by linarith) hN₂ hx₀
    (by linarith) hD.le hC₂.le (by linarith) hTn hS
    hC₁.le h₁ (by positivity) hU
  rw [← hF,mul_assoc F,mul_div_assoc (K'*K'*(4*Real.exp (B/2)))] at h₂
  have h₃ := hring hL hh hk hhK hkK (hcomm hL) hYK hWK (hs hL) (hj hL) φ hR
  rw [← ha,← hg] at h₃
  refine ⟨x,hx₀,?_,?_⟩
  · rw [← hy]
    exact overlap_collect ha₀ hC₃.le hF₀ (by positivity) (by positivity) (by positivity)
      (by positivity) h₂ h₃
  · have h₇ := (horb hL hn (hj hL) φ hφ' (by linarith : 0 ≤ T) hvT).2
    rw [← hx,← ha] at h₇
    exact h₇

/-- **The integrated current of a slowly varying packet is at least diffusive.** The packet has the
amplitudes `φ` on the infinite chain, and the time `T` is of the order of the size `n`. -/
theorem packet_lower {h k : Two d} (hh : hᴴ = h) (hk : kᴴ = k)
    (hcomm : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), Commute (hamiltonian hL h) (hamiltonian hL k))
    {q : One d} (hq : qᴴ = q) (hcons : Commute h (total q))
    (hs : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n),
      gibbs (hamiltonian hL h) β (hamiltonian hL (q ⊗ₖ (1 : One d))) = 0)
    (hj : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n),
      gibbs (hamiltonian hL h) β (hamiltonian hL (FiniteRow.density (openBond hh) q)) = 0)
    {κ : ℝ} (hκ : 0 < κ) (hover : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (hL : 4 ≤ n), κ ≤
      ‖connected (hamiltonian hL h) β (hamiltonian hL k) (hamiltonian hL (q ⊗ₖ (1 : One d))*
        hamiltonian hL (FiniteRow.density (openBond hh) q))/n‖)
    (G : GibbsLimit (openBond hh) β) (A : Charge G.equilibrium)
    (hA : A.j = G.form.embed (bondDensity (FiniteRow.density (openBond hh) q))) {K : ℝ}
    (hK : 0 ≤ K) (hvar : ∀ k u : ℝ, 0 ≤ u →
      A.spectrum.variance k u ≤ K*((1+u)*(1+Real.log (1+u))^14)) :
    ∃ v c : ℝ, 1 ≤ v ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (T : ℝ), 1 ≤ T → v*T ≤ n →
      n ≤ 2*v*T → ∀ φ : Fin n → ℝ, (∀ x, φ x ≠ 0 → 0 < x.val ∧ 2*x.val < n) →
      n*(Real.log n)^34*Packet.gap φ 1 ≤ ∑ x, φ x^2 →
      c*(n*(∑ x, φ x^2)/(Real.log n)^2) ≤ ‖Scale.orbit G.equilibrium.U T
        (G.equilibrium.packetSum (fun x : Fin n => (x.val:ℤ)) φ A.j)‖^2 := by
  obtain ⟨W,hWe⟩ : ∃ W, W = FiniteRow.density (openBond hh) q := ⟨_,rfl⟩
  obtain ⟨Y,hYe⟩ : ∃ Y, Y = q ⊗ₖ (1 : One d) := ⟨_,rfl⟩
  simp only [← hWe,← hYe] at hs hj hover hA
  obtain ⟨v,ρ,σ,D,C,hv,hρ,hρ',hσ,hσ',hD,hC,hest⟩ :=
    ring_estimate hh hk hcomm hq hcons hYe hWe hs hj G A hA hK hvar
  obtain ⟨c,hc,hnum⟩ := overlap_numerics hC hκ hσ hσ'
  have hsmall : ∀ᶠ n : ℕ in atTop, D*((n:ℝ)^4*ρ^n) < c^2/2 := by
    have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 4 hρ.le hρ').const_mul D
    rw [mul_zero] at h₁
    exact h₁.eventually_lt_const (by positivity)
  refine ⟨v,c^2/2,hv,by positivity,?_⟩
  filter_upwards [hnum,hover,hsmall,eventually_ge_atTop 64] with n hnum hover hsmall hn _ T hT hvT
    hTn φ hφ hgap
  have hL : 4 ≤ n := by omega
  have hn₁ : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  obtain ⟨a,ha⟩ : ∃ a, a = ∑ x, φ x^2 := ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; exact sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨g,hg⟩ : ∃ g, g = Packet.gap φ 1 := ⟨_,rfl⟩
  have hg₀ : 0 ≤ g := by rw [hg]; exact Packet.gap_nonneg _ _
  obtain ⟨x,hx₀,h₁,h₂⟩ := hest hL hn T hT hvT hTn φ hφ a g ha hg
  have h₄ := (mul_le_mul_of_nonneg_right (hover hL) ha₀).trans h₁
  rw [← mul_div_assoc C a,← mul_assoc C (Real.sqrt n*Real.log n)] at h₄
  rw [← ha,← hg] at hgap
  have h₆ := hnum a g x ha₀ hg₀ hx₀ hgap h₄
  rw [← ha]
  obtain ⟨y,hy⟩ : ∃ y, y = Real.log n := ⟨_,rfl⟩
  have hy₀ : 0 < y := by rw [hy]; exact Real.log_pos (by linarith)
  have hyn : y ≤ n := by rw [hy]; exact (Real.log_le_sub_one_of_pos hn₀).trans (by linarith)
  rw [← hy] at h₆ ⊢
  have h₈ := pow_le_pow_left₀ (by positivity) h₆ 2
  have h₉ : (c*(Real.sqrt n*Real.sqrt a/y))^2 = c^2*(n*a/y^2) := by
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hn₀.le,Real.sq_sqrt ha₀]
  rw [h₉] at h₈
  have h₁₀ : D*((n:ℝ)^3*ρ^n)*a ≤ c^2/2*(n*a/y^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc _ ≤ D*((n:ℝ)^3*ρ^n)*a*n^2 := by gcongr
      _ = D*((n:ℝ)^4*ρ^n)*(n*a) := by ring
      _ ≤ _ := by gcongr
  linarith

end Kpz.Yangian.Periodic
