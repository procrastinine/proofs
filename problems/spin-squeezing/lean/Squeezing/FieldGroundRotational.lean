module

public import Squeezing.FieldGroundEquivalence
public import Squeezing.QuadraticOrder
public import Squeezing.Axial

@[expose] public section

/-!
# Central charge in a rotationally invariant magnet

Every nonempty energy level of a rotationally invariant Hamiltonian
contains a vector of charge between -1/2 and 1/2. This can be seen by
finding a point of minimum absolute charge along the spin ladder.
Rewarding total spin in a variational problem then supplies a highly
polarized trial with bounded charge, without a locality assumption.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridGibbs Exchange
  HybridCasimir ChargeTorque

theorem central_index {ι : Type*} [Fintype ι] {E m r : ι → ℝ}
    (d : Axial.Entries E m r) (i : ι) :
    ∃ j, E j = E i ∧ |m j| ≤ 1/2 := by
  classical
  let s := Finset.univ.filter (fun j => E j = E i)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun j => (m j)^2) ⟨i,hi⟩
  have he := (Finset.mem_filter.mp hj).2
  refine ⟨j,he,abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! h
    have hr : r j = 0 := by
      rw [← d.row j]
      apply Finset.sum_eq_zero
      intro k _
      by_contra hk
      obtain ⟨hek,hm,_⟩ := d.jump j k hk
      have ht := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hek.trans he⟩)
      rw [hm] at ht
      nlinarith
    linarith [d.col_nonneg j]
  · by_contra! h
    have hr : r j + 2*m j = 0 := by
      rw [← d.col j]
      apply Finset.sum_eq_zero
      intro k _
      by_contra hk
      obtain ⟨hek,hm,_⟩ := d.jump k j hk
      have ht := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hek.symm.trans he⟩)
      rw [show m k = m j - 1 by linarith] at ht
      nlinarith
    linarith [d.row_nonneg j]

variable {N : ℕ} {K : Op N} {a E C r d q : ℝ} {v g : Space N}

theorem central_ground (hk : Rotational K) :
    ∃ (e q : ℝ) (g : Space N), Ground K e g ∧ jz N g = (q : ℂ) • g ∧ |q| ≤ 1/2 := by
  have hn : Module.finrank ℂ (Space N)=2^N := by simp [Space, finrank_euclideanSpace, Config]
  have hR : Commute K (jx N + Complex.I • transverse N 1 0) :=
    hk.x.add_right (HybridQuench.commute_scalar hk.y.symm _).symm
  obtain ⟨b,e,t,_,he,ht,_,⟨d⟩⟩ := (Axial.spin_ladder N).spectrum hn hk.symmetric hk.z hR
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  obtain ⟨j,hj,hq⟩ := central_index d i
  refine ⟨e j,t j,b j,⟨hk.symmetric,b.norm_eq_one _,he _,unit_lower ?_⟩,ht _,hq⟩
  intro w hw
  obtain ⟨k,hk'⟩ := trial_above_level K hk.symmetric b e he w hw
  rw [hj]
  exact (hi k (Finset.mem_univ _)).trans hk'

theorem system_energy (K : Op N) (a : ℝ) (v : Space N) :
    expval (system K a) v = expval K v + a*‖jz N v‖^2 := by
  rw [← z_square N]
  change (inner ℂ v (K v + (a:ℂ) • ((jz N)^2) v)).re = _
  rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem central_energy (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1)
    (hq : |q| ≤ 1/2) : ‖jz N g‖^2 ≤ 1/4 := by
  rw [hg, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one]
  nlinarith [abs_nonneg q]

theorem central_trial (hk : Rotational K) (g₀ : Ground K E v) :
    ∃ (q : ℝ) (g : Space N), Ground K E g ∧ jz N g = (q : ℂ) • g ∧ |q| ≤ 1/2 := by
  obtain ⟨e,q,g,hg,he,hq⟩ := central_ground hk
  have h := hg.minimum v
  have h' := g₀.minimum g
  rw [g₀.unit, g₀.mean] at h
  rw [hg.unit, hg.mean] at h'
  have hE : e = E := by linarith
  exact ⟨q,g,hE ▸ hg,he,hq⟩

theorem quadratic_edge (hk : Rotational K) (g₀ : Ground K E v)
    {e : ℝ} (g' : Ground (system K a) e g) (ha : 0 ≤ a) :
    E ≤ e ∧ e ≤ E + a/4 := by
  obtain ⟨_,w,hw,hz,hq⟩ := central_trial hk g₀
  have hl := g₀.minimum g
  rw [g'.unit] at hl
  have he := g'.mean
  rw [system_energy] at he
  have hu := g'.minimum w
  rw [hw.unit, system_energy, hw.mean] at hu
  exact ⟨by linarith [mul_nonneg ha (sq_nonneg ‖jz N g‖)],
    by linarith [mul_le_mul_of_nonneg_left (central_energy hz hw.unit hq) ha]⟩

theorem rotational_stiffness (hk : Rotational K) (g₀ : Ground K E v)
    {e : ℝ} (g' : Ground (system K a) e g) (ha : 0 ≤ a) :
    Stiff (system K a) e (N*a) (N*a/4) := by
  intro w hw
  have ht := g₀.minimum w
  rw [hw] at ht
  rw [system_energy]
  have h' : E ≤ expval K w := by linarith
  linarith only [mul_le_mul_of_nonneg_left (quadratic_edge hk g₀ g' ha).2
    (Nat.cast_nonneg (α:=ℝ) N), mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) N)]

theorem casimir_form (w : Space N) :
    expval (casimir N) w = ‖jx N w‖^2 + ‖transverse N 1 0 w‖^2 + ‖jz N w‖^2 := by
  rw [← planar_form, ←z_square]
  change (inner ℂ w (planar N w + ((jz N)^2) w)).re = _
  rw [inner_add_right, Complex.add_re]
  rfl

theorem casimir_coarse (hN : 0 < N) (w : Space N) (hw : ‖w‖ = 1) :
    expval (casimir N) w ≤ (N : ℝ)^2 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact (HybridCap.casimir_upper w hw).trans (by nlinarith)

/-- The auxiliary reward is as small as the energy window since the
Casimir has norm of order N². -/
def reward (K : Op N) (b : ℝ) : Op N := K + ((-b : ℝ) : ℂ) • casimir N

theorem reward_rotational (hk : Rotational K) (b : ℝ) : Rotational (reward K b) :=
  hk.add ((Rotational.total_spin N).scalar (-b))

theorem reward_form (K : Op N) (b : ℝ) (w : Space N) :
    expval (reward K b) w = expval K w - b*expval (casimir N) w := by
  change (inner ℂ w (K w + ((-b : ℝ) : ℂ) • casimir N w)).re = _
  rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul, neg_mul,
    ←sub_eq_add_neg]
  rfl

theorem balanced_preserves_energy (hk : Rotational K) (he : K g = (E:ℂ) • g) :
    K (balanced g) = (E:ℂ) • balanced g := by
  have hx : K (jx N g) = jx N (K g) := congrArg (fun A : Op N => A g) hk.x.eq
  simp only [balanced, filtered, map_smul, map_add, hx, he, smul_add]
  rw [smul_comm _ (E:ℂ), smul_comm _ (E:ℂ), smul_comm _ (E:ℂ)]

/-- Starting only from large total spin at mean energy within C a of
the lower edge of K, one can find a polarized vector at energy within
a constant times a of that edge, including the added term a Q².
No control on the original charge is required. -/
theorem rotational_trial (hk : Rotational K) {u : Space N} (g₀ : Ground K E u)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (hs : 2*C ≤ d*r)
    (hN : 1 ≤ r*(N:ℝ)^2)
    (hu : ‖v‖ = 1) (he : expval K v - E ≤ C*a)
    (ho : r*(N:ℝ)^2 ≤ expval (casimir N) v) :
    ∃ w : Space N, ‖w‖ = 1 ∧ expval (system K a) w - E ≤ (d+3)*a ∧
      Real.sqrt (r/8)*N ≤ expval (jx N) w := by
  have hn : 0 < N := by
    by_contra! h
    have : N = 0 := Nat.eq_zero_of_le_zero h
    norm_num [this] at hN
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let b := d*a/(N:ℝ)^2
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbn : b*(N:ℝ)^2 = d*a := div_mul_cancel₀ _ (by positivity)
  have hG := reward_rotational hk b
  obtain ⟨e,q,g,hg,hz,hq⟩ := central_ground hG
  have he' : e ≤ E - b*(r*(N:ℝ)^2)/2 := by
    have h := hg.minimum v
    rw [hu,reward_form] at h
    linarith only [h, he, mul_le_mul_of_nonneg_left ho hb.le,
      mul_le_mul_of_nonneg_left hs ha.le, congrArg (fun x => x*r) hbn]
  have hspin : r*(N:ℝ)^2/2 ≤ expval (casimir N) g := by
    have h := g₀.minimum g
    rw [hg.unit] at h
    have ht := hg.mean
    rw [reward_form] at ht
    apply (mul_le_mul_iff_of_pos_left hb).mp
    linarith only [he', h, ht]
  have hx : r/8*(N:ℝ)^2 ≤ ‖jx N g‖^2 := by
    rw [casimir_form, equal_planar hz] at hspin
    linarith only [hspin, hN, central_energy hz hg.unit hq]
  have hp : 0 < ‖jx N g‖ := by nlinarith [norm_nonneg (jx N g)]
  obtain ⟨hw,hxw⟩ := balanced_moments hz hg.unit hp
  refine ⟨balanced g,hw,?_,?_⟩
  · have ht := level_expval _ _ _ hw (balanced_preserves_energy hG hg.eigen)
    rw [reward_form] at ht
    have hq' : ‖jz N (balanced g)‖^2 ≤ 3 := by
      have h' : ‖jz N (balanced g)‖ ≤ 3/2 := (balanced_charge_norm hz hg.unit hp).trans
        (by linarith)
      nlinarith [norm_nonneg (jz N (balanced g))]
    rw [system_energy]
    linarith only [ht, he', hbn, mul_le_mul_of_nonneg_left hq' ha.le,
      mul_le_mul_of_nonneg_left (casimir_coarse hn _ hw) hb.le,
      show 0 ≤ b * (r*(N:ℝ)^2) by positivity]
  · rw [hxw]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]

end Squeezing.FieldGround
