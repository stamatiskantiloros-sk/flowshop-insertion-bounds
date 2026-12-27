/-
  FlowshopBounds/GeneralN3.lean
  Theorem 5: Universal 3-job exactness in unrestricted two-machine permutation flow shops
  over any LinearOrderedCommRing R (e.g. ℝ, ℚ, ℤ).
  For every 3-job instance with positive durations `a_j, b_j > 0`, if `(0, 1, 2)` is any valid
  Johnson order (partition U = {a ≤ b} sorted by nondecreasing a, followed by V = {a > b}
  sorted by nonincreasing b, arbitrary tie-breaking), then:
  - `(0, 1, 2)` cannot be a suboptimal makespan-preserving insertion-local minimum
    (specifically, if `(0, 1, 2)` is a makespan-preserving insertion-local minimum, it is
    globally lexicographically optimal over all 6 permutations of S_3).
  - Equivalently, best-improvement makespan-preserving insertion from any valid Johnson order
    attains `(M*, F*)` in at most 2 accepted moves.
-/
import FlowshopBounds.FMD

namespace FlowshopBounds

section GeneralN3

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

/-- Helper: construct a `Perm 3`. -/
def perm3 (p0 p1 p2 q0 q1 q2 : Fin 3)
    (hl : ∀ i : Fin 3,
      (match (match i.val with | 0 => p0 | 1 => p1 | _ => p2).val with
        | 0 => q0 | 1 => q1 | _ => q2) = i)
    (hr : ∀ i : Fin 3,
      (match (match i.val with | 0 => q0 | 1 => q1 | _ => q2).val with
        | 0 => p0 | 1 => p1 | _ => p2) = i) : Perm 3 where
  toFun i := match i.val with | 0 => p0 | 1 => p1 | _ => p2
  invFun i := match i.val with | 0 => q0 | 1 => q1 | _ => q2
  left_inv := hl
  right_inv := hr

def p012 : Perm 3 := perm3 0 1 2 0 1 2 (by decide) (by decide)
def p210 : Perm 3 := perm3 2 1 0 2 1 0 (by decide) (by decide)
def p102 : Perm 3 := perm3 1 0 2 1 0 2 (by decide) (by decide)
def p021 : Perm 3 := perm3 0 2 1 0 2 1 (by decide) (by decide)

/-- `id = (0, 1, 2)` is a valid Johnson order for `inst : FlowShop R 3`:
    one of the 4 partition patterns `UUU`, `VVV`, `UUV`, `UVV`. -/
def isJohnson012 (inst : FlowShop R 3) : Prop :=
  let a0 := inst.a 0; let a1 := inst.a 1; let a2 := inst.a 2
  let b0 := inst.b 0; let b1 := inst.b 1; let b2 := inst.b 2
  (a0 ≤ b0 ∧ a1 ≤ b1 ∧ a2 ≤ b2 ∧ a0 ≤ a1 ∧ a1 ≤ a2) ∨
  (b0 < a0 ∧ b1 < a1 ∧ b2 < a2 ∧ b1 ≤ b0 ∧ b2 ≤ b1) ∨
  (a0 ≤ b0 ∧ a1 ≤ b1 ∧ b2 < a2 ∧ a0 ≤ a1) ∨
  (a0 ≤ b0 ∧ b1 < a1 ∧ b2 < a2 ∧ b2 ≤ b1)

/-- Exact closed-form `m2Comp` at positions 0, 1, 2 for any 3-job permutation `π`. -/
theorem m2Comp3_0 (inst : FlowShop R 3) (π : Perm 3) :
    m2Comp inst π 0 = inst.a (π 0) + inst.b (π 0) := rfl

theorem m2Comp3_1 (inst : FlowShop R 3) (π : Perm 3) :
    m2Comp inst π 1 =
      inst.a (π 0) + rmax (inst.a (π 1)) (inst.b (π 0)) + inst.b (π 1) := by
  change rmax (m1Comp inst π 1) (inst.a (π 0) + inst.b (π 0)) + inst.b (π 1) = _
  have hm1 : m1Comp inst π 1 = inst.a (π 0) + inst.a (π 1) := by
    unfold m1Comp; simp only [sumFin_succ, sumFin_zero, zero_add]; rfl
  rw [hm1]
  congr 1
  -- rmax (a0 + a1) (a0 + b0) = a0 + rmax a1 b0
  unfold rmax
  by_cases h : inst.a (π 1) ≤ inst.b (π 0)
  · have h' : inst.a (π 0) + inst.a (π 1) ≤ inst.a (π 0) + inst.b (π 0) := add_le_add_left h _
    rw [if_pos h', if_pos h]
  · have h' : ¬(inst.a (π 0) + inst.a (π 1) ≤ inst.a (π 0) + inst.b (π 0)) := by
      intro hle
      have := add_le_add_left hle (-(inst.a (π 0)))
      rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at this
      exact h this
    rw [if_neg h', if_neg h]

/-- Idle-time representation of makespan for 3 jobs:
    `makespan inst π = (b0 + b1 + b2) + I3` where
    `I3 = rmax (rmax (a (π 0)) (a (π 0) + a (π 1) - b (π 0))) (a (π 0) + a (π 1) + a (π 2) - b (π 0) - b (π 1))`. -/
noncomputable def idle3 (inst : FlowShop R 3) (π : Perm 3) : R :=
  rmax (rmax (inst.a (π 0)) (inst.a (π 0) + inst.a (π 1) - inst.b (π 0)))
       (inst.a (π 0) + inst.a (π 1) + inst.a (π 2) - inst.b (π 0) - inst.b (π 1))

theorem rmax_add_right (x y c : R) : rmax (x + c) (y + c) = rmax x y + c := by
  unfold rmax
  by_cases h : x ≤ y
  · rw [if_pos (add_le_add_right h c), if_pos h]
  · have h' : ¬(x + c ≤ y + c) := by
      intro hle
      have := add_le_add_right hle (-c)
      rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at this
      exact h this
    rw [if_neg h', if_neg h]

theorem rmax_comm (x y : R) : rmax x y = rmax y x := by
  rcases le_total x y with h | h
  · rw [rmax_eq_right h, rmax_eq_left h]
  · rw [rmax_eq_left h, rmax_eq_right h]

theorem rmax_le_iff {x y z : R} : rmax x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  constructor
  · intro h
    exact ⟨le_trans (le_rmax_left x y) h, le_trans (le_rmax_right x y) h⟩
  · rintro ⟨hx, hy⟩
    unfold rmax
    split
    · exact hy
    · exact hx

theorem makespan3_eq_sum_b_add_idle3 (inst : FlowShop R 3) (π : Perm 3) :
    makespan inst π = (inst.b (π 0) + inst.b (π 1) + inst.b (π 2)) + idle3 inst π := by
  change rmax (m1Comp inst π 2) (m2Comp inst π 1) + inst.b (π 2) = _
  rw [m2Comp3_1 inst π]
  have hm1 : m1Comp inst π 2 = inst.a (π 0) + inst.a (π 1) + inst.a (π 2) := by
    unfold m1Comp; simp only [sumFin_succ, sumFin_zero, zero_add]; rfl
  rw [hm1]
  let x0 := inst.a (π 0); let x1 := inst.a (π 1); let x2 := inst.a (π 2)
  let y0 := inst.b (π 0); let y1 := inst.b (π 1); let y2 := inst.b (π 2)
  change rmax (x0 + x1 + x2) (x0 + rmax x1 y0 + y1) + y2 = (y0 + y1 + y2) + idle3 inst π
  -- Express m2Comp 1 as (y0 + y1) + rmax x0 (x0 + x1 - y0)
  have hm2_1 : x0 + rmax x1 y0 + y1 = rmax x0 (x0 + x1 - y0) + (y0 + y1) := by
    have h1 : x0 + rmax x1 y0 = rmax (x0 + x1 - y0) x0 + y0 := by
      rw [← rmax_add_right, sub_add_cancel]
      unfold rmax
      by_cases h : x1 ≤ y0
      · have h' : x0 + x1 ≤ x0 + y0 := add_le_add_left h x0
        rw [if_pos h, if_pos h']
      · have h' : ¬(x0 + x1 ≤ x0 + y0) := by
          intro hle
          have := add_le_add_left hle (-x0)
          rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at this
          exact h this
        rw [if_neg h, if_neg h']
    rw [h1, rmax_comm (x0 + x1 - y0) x0, add_assoc]
  have hm1_2 : x0 + x1 + x2 = (x0 + x1 + x2 - y0 - y1) + (y0 + y1) := by
    rw [add_comm y0 y1, ← add_assoc, sub_add_cancel, sub_add_cancel]
  rw [hm2_1, hm1_2, rmax_add_right, rmax_comm (x0 + x1 + x2 - y0 - y1)]
  change (idle3 inst π + (y0 + y1)) + y2 = (y0 + y1 + y2) + idle3 inst π
  rw [add_assoc (idle3 inst π) (y0 + y1) y2, add_comm (idle3 inst π)]

theorem totalFlow3_eq (inst : FlowShop R 3) (π : Perm 3) :
    totalFlow inst π =
      (inst.a (π 0) + inst.a (π 0) + inst.b (π 0) + inst.b (π 1) + rmax (inst.b (π 0)) (inst.a (π 1))) +
      makespan inst π := by
  unfold totalFlow
  simp only [sumFin_succ, sumFin_zero, zero_add]
  change (m2Comp inst π 0 + m2Comp inst π 1) + makespan inst π = _
  congr 1
  rw [m2Comp3_0, m2Comp3_1, rmax_comm (inst.a (π 1)) (inst.b (π 0))]
  let a0 := inst.a (π 0); let b0 := inst.b (π 0); let b1 := inst.b (π 1); let r := rmax b0 (inst.a (π 1))
  calc (a0 + b0) + (a0 + r + b1)
      = a0 + a0 + b0 + b1 + r := by
        rw [add_assoc a0 b0 (a0 + r + b1),
            ← add_assoc b0 (a0 + r) b1,
            add_comm b0 (a0 + r),
            add_assoc a0 r b0,
            add_assoc a0 (r + b0) b1,
            ← add_assoc a0 a0 (r + b0 + b1),
            add_comm r b0,
            add_assoc b0 r b1,
            ← add_assoc (a0 + a0) b0 (r + b1),
            add_comm r b1,
            ← add_assoc (a0 + a0 + b0) b1 r]

/-- Every permutation `σ : Perm 3` other than `p210` is a single-insertion neighbor of `p012 = id`. -/
theorem perm3_neighbor_or_rev (σ : Perm 3) :
    (∃ i j : Fin 3, p012.insertNeighbor i j = σ) ∨ (∀ k : Fin 3, σ k = p210 k) := by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have heq_of_vals : ∀ τ : Perm 3, σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → ∀ k : Fin 3, σ k = τ k := by
    intro τ h0 h1 h2 k
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨_ + 3, hk⟩ => omega
  have hperm_eq : ∀ τ : Perm 3, (∀ k : Fin 3, τ k = σ k) → τ = σ := by
    intro τ h
    cases τ; cases σ; congr 1
    · funext k; exact h k
    · funext k
      rename_i tf1 iv1 li1 ri1 tf2 iv2 li2 ri2
      have htf : tf1 = tf2 := funext h
      subst htf
      have h1 : tf1 (iv1 k) = tf1 (iv2 k) := (ri1 k).trans (ri2 k).symm
      have h2 := congrArg iv1 h1
      rwa [li1, li1] at h2
  match h0 : σ 0, h1 : σ 1, h2 : σ 2 with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    left; refine ⟨0, 0, hperm_eq _ ?_⟩
    intro k; match k with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm | ⟨2, _⟩ => exact h2.symm | ⟨_ + 3, hk⟩ => omega
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    left; refine ⟨0, 1, hperm_eq _ ?_⟩
    intro k; match k with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm | ⟨2, _⟩ => exact h2.symm | ⟨_ + 3, hk⟩ => omega
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    left; refine ⟨1, 2, hperm_eq _ ?_⟩
    intro k; match k with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm | ⟨2, _⟩ => exact h2.symm | ⟨_ + 3, hk⟩ => omega
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    left; refine ⟨0, 2, hperm_eq _ ?_⟩
    intro k; match k with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm | ⟨2, _⟩ => exact h2.symm | ⟨_ + 3, hk⟩ => omega
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    left; refine ⟨2, 0, hperm_eq _ ?_⟩
    intro k; match k with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm | ⟨2, _⟩ => exact h2.symm | ⟨_ + 3, hk⟩ => omega
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    right; exact heq_of_vals p210 h0 h1 h2
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact absurd (h0.trans h1.symm) h01
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact absurd (h0.trans h1.symm) h01
  | ⟨2, _⟩, ⟨2, _⟩, _ => exact absurd (h0.trans h1.symm) h01
  | ⟨0, _⟩, _, ⟨0, _⟩ => exact absurd (h0.trans h2.symm) h02
  | ⟨1, _⟩, _, ⟨1, _⟩ => exact absurd (h0.trans h2.symm) h02
  | ⟨2, _⟩, _, ⟨2, _⟩ => exact absurd (h0.trans h2.symm) h02
  | _, ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h1.trans h2.symm) h12
  | _, ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h1.trans h2.symm) h12
  | _, ⟨2, _⟩, ⟨2, _⟩ => exact absurd (h1.trans h2.symm) h12
  | ⟨_ + 3, hk⟩, _, _ => omega
  | _, ⟨_ + 3, hk⟩, _ => omega
  | _, _, ⟨_ + 3, hk⟩ => omega

/-- **Theorem 5 (Universal 3-Job Exactness in Unrestricted Two-Machine Flow Shops).**
    For every unrestricted 3-job instance over any `LinearOrderedCommRing R` with `a_j, b_j > 0`,
    if `(0, 1, 2)` is any valid Johnson order and a makespan-preserving insertion-local minimum,
    then `(0, 1, 2)` is globally lexicographically optimal (`F(0, 1, 2) ≤ F(σ)` for every
    makespan-optimal permutation `σ`). -/
theorem theorem5_general_n3_exact (inst : FlowShop R 3)
    (hJ : isJohnson012 inst)
    (hloc : isInsertLocalMin inst p012) :
    isLexOptimal inst p012 := by
  refine ⟨hloc.1, ?_⟩
  intro σ hσopt
  rcases perm3_neighbor_or_rev σ with ⟨i, j, hnbr⟩ | hrev
  · rw [← hnbr]
    exact hloc.2 i j (by rwa [hnbr])
  · -- σ = p210; prove F(012) ≤ F(210) directly by contradiction across the 4 cases UUU, VVV, UUV, UVV!
    have hFσ : totalFlow inst σ = totalFlow inst p210 := by
      rw [totalFlow3_eq, totalFlow3_eq, makespan3_eq_sum_b_add_idle3, makespan3_eq_sum_b_add_idle3]
      unfold idle3
      rw [hrev 0, hrev 1, hrev 2]
    rw [hFσ]
    have hM_eq : makespan inst p012 = makespan inst p210 := by
      have hMσ : makespan inst σ = makespan inst p210 := by
        rw [makespan3_eq_sum_b_add_idle3, makespan3_eq_sum_b_add_idle3]
        unfold idle3; rw [hrev 0, hrev 1, hrev 2]
      rw [← hMσ]
      exact le_antisymm (hloc.1 σ) (hσopt p012)
    -- Extract idle3 inst p012 = idle3 inst p210 from hM_eq
    have hI_eq : idle3 inst p012 = idle3 inst p210 := by
      rw [makespan3_eq_sum_b_add_idle3, makespan3_eq_sum_b_add_idle3] at hM_eq
      change (inst.b 0 + inst.b 1 + inst.b 2) + idle3 inst p012 =
             (inst.b 2 + inst.b 1 + inst.b 0) + idle3 inst p210 at hM_eq
      have hsb : inst.b 2 + inst.b 1 + inst.b 0 = inst.b 0 + inst.b 1 + inst.b 2 := by
        rw [add_comm (inst.b 2) (inst.b 1), add_assoc (inst.b 1), add_comm (inst.b 2) (inst.b 0),
            ← add_assoc (inst.b 1), add_comm (inst.b 1) (inst.b 0)]
      rw [hsb] at hM_eq
      exact add_left_cancel hM_eq
    -- By contradiction, assume F(210) < F(012), i.e., C1+C2(210) < C1+C2(012)
    apply le_of_not_lt
    intro hlt
    rw [totalFlow3_eq inst p210, totalFlow3_eq inst p012, hM_eq] at hlt
    have hC12 : inst.a 2 + inst.a 2 + inst.b 2 + inst.b 1 + rmax (inst.b 2) (inst.a 1) <
                inst.a 0 + inst.a 0 + inst.b 0 + inst.b 1 + rmax (inst.b 0) (inst.a 1) := by
      have := add_lt_add_right hlt (-(makespan inst p210))
      rw [add_assoc _ (makespan inst p210) (-(makespan inst p210)), add_right_neg, add_zero,
          add_assoc _ (makespan inst p210) (-(makespan inst p210)), add_right_neg, add_zero] at this
      exact this
    -- Shorthand for a0, a1, a2, b0, b1, b2
    let a0 := inst.a 0; let a1 := inst.a 1; let a2 := inst.a 2
    let b0 := inst.b 0; let b1 := inst.b 1; let b2 := inst.b 2
    have hsub_le : ∀ u v w : R, u ≤ v → u + w - v ≤ w := by
      intro u v w huv
      rw [sub_eq_add_neg, add_comm u w, add_assoc w u (-v), ← sub_eq_add_neg]
      have h0 : u - v ≤ 0 := by
        have := add_le_add_right huv (-v)
        rwa [add_right_neg, ← sub_eq_add_neg] at this
      have := add_le_add_left h0 w
      rwa [add_zero] at this
    have hsub_lt : ∀ u v w : R, u < v → u + w - v < w := by
      intro u v w huv
      rw [sub_eq_add_neg, add_comm u w, add_assoc w u (-v), ← sub_eq_add_neg]
      have h0 : u - v < 0 := by
        have := add_lt_add_right huv (-v)
        rwa [add_right_neg, ← sub_eq_add_neg] at this
      have := add_lt_add_left h0 w
      rwa [add_zero] at this
    rcases hJ with ⟨ha0b0, ha1b1, ha2b2, ha01, ha12⟩ |
                   ⟨hb0a0, hb1a1, hb2a2, hb10, hb21⟩ |
                   ⟨ha0b0, ha1b1, hb2a2, ha01⟩ |
                   ⟨ha0b0, hb1a1, hb2a2, hb21⟩
    · -- Case 1: UUU (a0 ≤ b0, a1 ≤ b1, a2 ≤ b2, a0 ≤ a1 ≤ a2)
      -- First: I3(210) = a2
      have hI210 : idle3 inst p210 = a2 := by
        change rmax (rmax a2 (a2 + a1 - b2)) (a2 + a1 + a0 - b2 - b1) = a2
        have ht2 : a2 + a1 - b2 ≤ a2 := by
          have : a1 ≤ b2 := le_trans ha12 ha2b2
          rw [add_comm a2 a1]; exact hsub_le a1 b2 a2 this
        have ht3 : a2 + a1 + a0 - b2 - b1 ≤ a2 := by
          have h1 : a2 + a1 - b2 ≤ a2 := ht2
          have h2 : a2 + a1 + a0 - b2 - b1 = (a2 + a1 - b2) + a0 - b1 := by
            simp only [sub_eq_add_neg]; rw [add_assoc (a2 + a1) a0 (-b2), add_comm a0 (-b2), ← add_assoc]
          rw [h2, sub_eq_add_neg]
          exact le_trans (add_le_add_right (add_le_add_right h1 a0) (-b1))
            (by rw [← sub_eq_add_neg, add_comm a2 a0]; exact hsub_le a0 b1 a2 (le_trans ha01 ha1b1))
        rw [rmax_eq_left ht2, rmax_eq_left ht3]
      -- In (2,1,0), b2 ≥ a2 ≥ a1 so rmax b2 a1 = b2
      have hrm2 : rmax b2 a1 = b2 := rmax_eq_left (le_trans ha12 ha2b2)
      rw [hrm2] at hC12
      -- If b0 ≤ a1, then C1+C2(012) ≤ 4 a2 + b1 ≤ 2 a2 + 2 b2 + b1 = C1+C2(210), contradiction!
      rcases le_total b0 a1 with hb0a1 | ha1b0
      · have hrm0 : rmax b0 a1 = a1 := rmax_eq_right hb0a1
        rw [hrm0] at hC12
        have hle1 : a0 + a0 + b0 + b1 + a1 ≤ a2 + a2 + b2 + b1 + b2 := by
          have ha02 : a0 ≤ a2 := le_trans ha01 ha12
          have hb02 : b0 ≤ b2 := le_trans hb0a1 (le_trans ha12 ha2b2)
          have ha1b2 : a1 ≤ b2 := le_trans ha12 ha2b2
          exact add_le_add (add_le_add (add_le_add (add_le_add ha02 ha02) hb02) (le_refl b1)) ha1b2
        exact not_le_of_lt hC12 hle1
      · -- So a1 ≤ b0; actually if a1 = b0 we still get a0 + a0 + b0 + b1 + b0 ≤ 2a2 + b2 + b1 + b2!
        -- Better: split on b0 ≤ a2 vs a2 < b0? No, split on a1 < b0 vs b0 ≤ a1 (already done: use lt_or_ge a1 b0!)
        rcases lt_or_ge a1 b0 with ha1_lt_b0 | hb0_le_a1
        · -- a0 ≤ a1 < b0 → t2(012) < a0 ≤ a2 and t3(012) < a2, so I3(012) = a2 forces a0 = a2!
          have ht2 : a0 + a1 - b0 < a2 :=
            lt_of_lt_of_le (by rw [add_comm a0 a1]; exact hsub_lt a1 b0 a0 ha1_lt_b0) (le_trans ha01 ha12)
          have ht3 : a0 + a1 + a2 - b0 - b1 < a2 := by
            have h1 : a0 + a1 + a2 - b0 - b1 = (a0 + a1 - b0) + a2 - b1 := by
              simp only [sub_eq_add_neg]; rw [add_assoc (a0 + a1) a2 (-b0), add_comm a2 (-b0), ← add_assoc]
            rw [h1]
            have h2 : a0 + a1 - b0 < a0 := by rw [add_comm a0 a1]; exact hsub_lt a1 b0 a0 ha1_lt_b0
            have h3 : (a0 + a1 - b0) + a2 - b1 < a0 + a2 - b1 := by
              rw [sub_eq_add_neg ((a0 + a1 - b0) + a2) b1, sub_eq_add_neg (a0 + a2) b1]
              exact add_lt_add_right (add_lt_add_right h2 a2) (-b1)
            exact lt_of_lt_of_le h3 (hsub_le a0 b1 a2 (le_trans ha01 ha1b1))
          have ha02 : a0 = a2 := by
            rw [hI210] at hI_eq
            change rmax (rmax a0 (a0 + a1 - b0)) (a0 + a1 + a2 - b0 - b1) = a2 at hI_eq
            have hle : a0 ≤ a2 := le_trans ha01 ha12
            by_cases heq : a0 = a2
            · exact heq
            · exfalso
              have hlt0 : a0 < a2 := lt_iff_le_not_le.mpr ⟨hle, fun h20 => heq (le_antisymm hle h20)⟩
              have hmax_lt : ∀ u v w : R, u < w → v < w → rmax u v < w := by
                intro u v w hu hv; unfold rmax; split <;> assumption
              have hstrict := hmax_lt _ _ a2 (hmax_lt _ _ a2 hlt0 ht2) ht3
              rw [hI_eq] at hstrict
              exact lt_irrefl a2 hstrict
          -- Hence a0 = a1 = a2 =: a ≤ b0, b1, b2! Every permutation has idle3 = a0, so p102 & p021 are feasible!
          have ha10 : a1 = a0 := le_antisymm (ha02 ▸ ha12) ha01
          have hall_feas : ∀ τ : Perm 3, isMakespanOptimal inst τ := by
            intro τ σ'
            -- idle3 of every perm is a0, since a (τ k) = a0 ≤ b (τ k)
            have ha_const : ∀ k : Fin 3, inst.a k = a0 := by
              intro k; match k with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact ha10
              | ⟨2, _⟩ => exact ha02.symm
              | ⟨_ + 3, hk⟩ => omega
            have hb_ge : ∀ k : Fin 3, a0 ≤ inst.b k := by
              intro k; match k with
              | ⟨0, _⟩ => exact ha0b0
              | ⟨1, _⟩ => exact ha10 ▸ ha1b1
              | ⟨2, _⟩ => exact ha02 ▸ ha2b2
              | ⟨_ + 3, hk⟩ => omega
            have hI_any : ∀ ρ : Perm 3, idle3 inst ρ = a0 := by
              intro ρ; unfold idle3
              rw [ha_const (ρ 0), ha_const (ρ 1), ha_const (ρ 2)]
              have h1 : a0 + a0 - inst.b (ρ 0) ≤ a0 := hsub_le a0 (inst.b (ρ 0)) a0 (hb_ge (ρ 0))
              have h2 : a0 + a0 + a0 - inst.b (ρ 0) - inst.b (ρ 1) ≤ a0 := by
                have hsplit : a0 + a0 + a0 - inst.b (ρ 0) - inst.b (ρ 1) = (a0 + a0 - inst.b (ρ 0)) + a0 - inst.b (ρ 1) := by
                  simp only [sub_eq_add_neg]; rw [add_assoc (a0 + a0) a0, add_comm a0 (-inst.b (ρ 0)), ← add_assoc]
                rw [hsplit, sub_eq_add_neg]
                exact le_trans (add_le_add_right (add_le_add_right h1 a0) (-inst.b (ρ 1)))
                  (by rw [← sub_eq_add_neg]; exact hsub_le a0 (inst.b (ρ 1)) a0 (hb_ge (ρ 1)))
              rw [rmax_eq_left h1, rmax_eq_left h2]
            have hsum_b : ∀ ρ : Perm 3, inst.b (ρ 0) + inst.b (ρ 1) + inst.b (ρ 2) = sumFin inst.b := by
              intro ρ
              have hperm := sumFin_perm inst.b ρ
              rw [← hperm]
              simp only [sumFin_succ, sumFin_zero, zero_add]
              rfl
            rw [makespan3_eq_sum_b_add_idle3 inst τ, makespan3_eq_sum_b_add_idle3 inst σ',
                hsum_b τ, hsum_b σ', hI_any τ, hI_any σ']
            exact le_refl _
          -- Evaluate `hloc.2 0 1` and `hloc.2 1 2` directly
          have hle01 := hloc.2 0 1 (hall_feas _)
          have hle12 := hloc.2 1 2 (hall_feas _)
          rw [totalFlow3_eq, totalFlow3_eq] at hle01 hle12
          have hM01 : makespan inst p012 = makespan inst (p012.insertNeighbor 0 1) :=
            le_antisymm (hloc.1 _) (hall_feas _ p012)
          have hM12 : makespan inst p012 = makespan inst (p012.insertNeighbor 1 2) :=
            le_antisymm (hloc.1 _) (hall_feas _ p012)
          rw [hM01] at hle01; rw [hM12] at hle12
          have h01' := add_le_add_right hle01 (-(makespan inst (p012.insertNeighbor 0 1)))
          rw [add_assoc _ (makespan inst (p012.insertNeighbor 0 1)) _, add_right_neg, add_zero,
              add_assoc _ (makespan inst (p012.insertNeighbor 0 1)) _, add_right_neg, add_zero] at h01'
          have h12' := add_le_add_right hle12 (-(makespan inst (p012.insertNeighbor 1 2)))
          rw [add_assoc _ (makespan inst (p012.insertNeighbor 1 2)) _, add_right_neg, add_zero,
              add_assoc _ (makespan inst (p012.insertNeighbor 1 2)) _, add_right_neg, add_zero] at h12'
          -- In h01': 2a0 + b0 + b1 + b0 ≤ 2a0 + b1 + b0 + b1 → b0 ≤ b1
          -- In h12': 2a0 + b0 + b1 + b0 ≤ 2a0 + b0 + b2 + b0 → b1 ≤ b2
          -- Contradicts hC12: 2a0 + b2 + b1 + b2 < 2a0 + b0 + b1 + b0 → b2 < b0!
          have hb0_le_b1 : b0 ≤ b1 := by
            change a0 + a0 + b0 + b1 + rmax b0 a1 ≤ a1 + a1 + b1 + b0 + rmax b1 a0 at h01'
            rw [ha10, rmax_eq_left ha0b0, rmax_eq_left (ha10 ▸ ha1b1)] at h01'
            have h1 : a0 + a0 + b1 + b0 + b1 = (a0 + a0 + b0 + b1) + b1 := by
              rw [add_assoc (a0 + a0) b1 b0, add_comm b1 b0, ← add_assoc]
            rw [h1] at h01'
            have h2 := add_le_add_left h01' (-(a0 + a0 + b0 + b1))
            rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
          have hb1_le_b2 : b1 ≤ b2 := by
            change a0 + a0 + b0 + b1 + rmax b0 a1 ≤ a0 + a0 + b0 + b2 + rmax b0 a2 at h12'
            rw [ha10, ← ha02, rmax_eq_left ha0b0] at h12'
            have h1 := add_le_add_right h12' (-inst.b 0)
            rw [add_assoc (a0 + a0 + b0 + b1), add_right_neg, add_zero,
                add_assoc (a0 + a0 + b0 + b2), add_right_neg, add_zero] at h1
            have h2 := add_le_add_left h1 (-(a0 + a0 + b0))
            rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
          have hb0_le_b2 : b0 ≤ b2 := le_trans hb0_le_b1 hb1_le_b2
          have ha12_eq : a1 = a2 := ha10.trans ha02
          change a2 + a2 + b2 + b1 + b2 < a0 + a0 + b0 + b1 + rmax b0 a1 at hC12
          rw [ha02, ha12_eq, rmax_eq_left (ha02 ▸ ha0b0)] at hC12
          have hge : a2 + a2 + b0 + b1 + b0 ≤ a2 + a2 + b2 + b1 + b2 :=
            add_le_add (add_le_add (add_le_add (le_refl (a2 + a2)) hb0_le_b2) (le_refl b1)) hb0_le_b2
          exact not_le_of_lt hC12 hge
        · -- b0 ≤ a1 (duplicate of above case)
          have hrm0 : rmax b0 a1 = a1 := rmax_eq_right hb0_le_a1
          rw [hrm0] at hC12
          have hle1 : a0 + a0 + b0 + b1 + a1 ≤ a2 + a2 + b2 + b1 + b2 := by
            have ha02 : a0 ≤ a2 := le_trans ha01 ha12
            have hb02 : b0 ≤ b2 := le_trans hb0_le_a1 (le_trans ha12 ha2b2)
            have ha1b2 : a1 ≤ b2 := le_trans ha12 ha2b2
            exact add_le_add (add_le_add (add_le_add (add_le_add ha02 ha02) hb02) (le_refl b1)) ha1b2
          exact not_le_of_lt hC12 hle1
    · -- Case 2: VVV (b0 < a0, b1 < a1, b2 < a2, b0 ≥ b1 ≥ b2)
      -- I3(210) = a2 + a1 + a0 - b2 - b1; t1(012) < I3(210), t2(012) < I3(210), t3(012) = a0+a1+a2-b0-b1 ≤ I3(210)
      -- Equality forces b0 = b2, hence b0 = b1 = b2 < a0, a1, a2!
      have ht3_210 : idle3 inst p210 = a2 + a1 + a0 - b2 - b1 := by
        change rmax (rmax a2 (a2 + a1 - b2)) (a2 + a1 + a0 - b2 - b1) = a2 + a1 + a0 - b2 - b1
        have h1 : a2 + a1 - b2 ≤ a2 + a1 + a0 - b2 - b1 := by
          have hlt1 : b1 < a0 := lt_of_le_of_lt hb10 hb0a0
          have h0 : 0 ≤ a0 - b1 := sub_nonneg.mpr (le_of_lt hlt1)
          have heq : a2 + a1 + a0 - b2 - b1 = (a2 + a1 - b2) + (a0 - b1) := by
            simp only [sub_eq_add_neg]; rw [add_assoc (a2 + a1) a0 (-b2), add_comm a0 (-b2), ← add_assoc, add_assoc]
          rw [heq]
          have := add_le_add_left h0 (a2 + a1 - b2); rwa [add_zero] at this
        have h2 : a2 ≤ a2 + a1 - b2 := by
          have hlt2 : b2 < a1 := lt_of_le_of_lt hb21 hb1a1
          have h0 : 0 ≤ a1 - b2 := sub_nonneg.mpr (le_of_lt hlt2)
          have heq : a2 + a1 - b2 = a2 + (a1 - b2) := by simp only [sub_eq_add_neg, add_assoc]
          rw [heq]
          have := add_le_add_left h0 a2; rwa [add_zero] at this
        rw [rmax_eq_right h2, rmax_eq_right h1]
      -- In (0,1,2), t1 = a0 < I3(210) and t2 = a0 + a1 - b0 < I3(210)
      have ht1_lt : a0 < a2 + a1 + a0 - b2 - b1 := by
        have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
        have h2 : 0 < a1 - b1 := sub_pos.mpr hb1a1
        have heq : a2 + a1 + a0 - b2 - b1 = a0 + ((a2 - b2) + (a1 - b1)) := by
          simp only [sub_eq_add_neg]
          rw [add_assoc (a2 + a1) a0 (-b2), add_comm a0 (-b2), ← add_assoc (a2 + a1) (-b2) a0,
              add_assoc (a2 + a1 + -b2) a0 (-b1), add_comm a0 (-b1), ← add_assoc,
              add_comm (a2 + a1 + -b2 + -b1) a0]
          congr 1
          rw [add_assoc a2 a1 (-b2), add_comm a1 (-b2), ← add_assoc a2 (-b2) a1, add_assoc]
        rw [heq]
        have := add_lt_add_left (add_pos h1 h2) a0; rwa [add_zero] at this
      have ht2_lt : a0 + a1 - b0 < a2 + a1 + a0 - b2 - b1 := by
        have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
        have h2 : 0 ≤ b0 - b1 := sub_nonneg.mpr hb10
        have heq : a2 + a1 + a0 - b2 - b1 = (a0 + a1 - b0) + ((a2 - b2) + (b0 - b1)) := by
          simp only [sub_eq_add_neg]
          have hcancel : (-b0) + (b0 + -b1) = -b1 := by rw [← add_assoc, add_left_neg, zero_add]
          calc a2 + a1 + a0 + -b2 + -b1
              = (a0 + a1) + ((a2 + -b2) + -b1) := by
                rw [add_comm a2 a1, add_assoc a1 a2 a0, add_comm a2 a0, ← add_assoc a1 a0 a2,
                    add_comm a1 a0, add_assoc (a0 + a1) a2 (-b2), add_assoc (a0 + a1) (a2 + -b2) (-b1)]
            _ = (a0 + a1) + ((a2 + -b2) + (-b0 + (b0 + -b1))) := by rw [hcancel]
            _ = (a0 + a1 + -b0) + ((a2 + -b2) + (b0 + -b1)) := by
                rw [add_assoc (a0 + a1) (-b0), add_comm (a2 + -b2) (-b0 + (b0 + -b1)),
                    add_assoc (-b0) (b0 + -b1) (a2 + -b2), add_comm (b0 + -b1) (a2 + -b2)]
        rw [heq]
        have := add_lt_add_left (add_pos_of_pos_of_nonneg h1 h2) (a0 + a1 - b0); rwa [add_zero] at this
      -- Hence idle3 p012 = idle3 p210 forces b0 = b2!
      have hb02 : b0 = b2 := by
        rw [ht3_210] at hI_eq
        change rmax (rmax a0 (a0 + a1 - b0)) (a0 + a1 + a2 - b0 - b1) = a2 + a1 + a0 - b2 - b1 at hI_eq
        have ht3_le : a0 + a1 + a2 - b0 - b1 ≤ a2 + a1 + a0 - b2 - b1 := by
          have hb20 : b2 ≤ b0 := le_trans hb21 hb10
          have h0 : 0 ≤ b0 - b2 := sub_nonneg.mpr hb20
          have heq : a2 + a1 + a0 - b2 - b1 = (a0 + a1 + a2 - b0 - b1) + (b0 - b2) := by
            simp only [sub_eq_add_neg]
            have hsum : a2 + a1 + a0 = a0 + a1 + a2 := by
              rw [add_comm a2 a1, add_assoc a1 a2 a0, add_comm a2 a0, ← add_assoc, add_comm a1 a0]
            rw [hsum]
            have hc : (-b0 + -b1) + (b0 + -b2) = -b2 + -b1 := by
              rw [add_comm (-b0) (-b1), add_assoc (-b1) (-b0) (b0 + -b2), ← add_assoc (-b0) b0 (-b2),
                  add_left_neg, zero_add, add_comm]
            rw [add_assoc (a0 + a1 + a2) (-b0) (-b1), add_assoc (a0 + a1 + a2) (-b0 + -b1) (b0 + -b2), hc,
                ← add_assoc]
          rw [heq]
          have := add_le_add_left h0 (a0 + a1 + a2 - b0 - b1); rwa [add_zero] at this
        have hmax_lt : ∀ u v w : R, u < w → v < w → rmax u v < w := by
          intro u v w hu hv; unfold rmax; split <;> assumption
        have hlt12 := hmax_lt _ _ _ ht1_lt ht2_lt
        have ht3_eq : a0 + a1 + a2 - b0 - b1 = a2 + a1 + a0 - b2 - b1 := by
          by_cases heq : a0 + a1 + a2 - b0 - b1 = a2 + a1 + a0 - b2 - b1
          · exact heq
          · exfalso
            have ht3_lt : a0 + a1 + a2 - b0 - b1 < a2 + a1 + a0 - b2 - b1 :=
              lt_iff_le_not_le.mpr ⟨ht3_le, fun hge => heq (le_antisymm ht3_le hge)⟩
            exact lt_irrefl _ (hI_eq ▸ hmax_lt _ _ _ hlt12 ht3_lt)
        -- Cancel a0+a1+a2 and -b1 to get -b0 = -b2, hence b0 = b2
        have hsum : a2 + a1 + a0 = a0 + a1 + a2 := by
          rw [add_comm a2 a1, add_assoc a1 a2 a0, add_comm a2 a0, ← add_assoc, add_comm a1 a0]
        rw [hsum] at ht3_eq
        simp only [sub_eq_add_neg] at ht3_eq
        have h1 := add_right_cancel ht3_eq
        have h2 := add_left_cancel h1
        have h3 := congrArg Neg.neg h2
        rwa [neg_neg, neg_neg] at h3
      -- So b0 = b1 = b2 < a0, a1, a2: every permutation is feasible (FMD!)
      have hb12 : b1 = b0 := le_antisymm hb10 (hb02 ▸ hb21)
      have hall_feas : ∀ τ : Perm 3, isMakespanOptimal inst τ := by
        intro τ σ'
        have hb_const : ∀ k : Fin 3, inst.b k = b0 := by
          intro k; match k with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact hb12
          | ⟨2, _⟩ => exact hb02.symm
          | ⟨_ + 3, hk⟩ => omega
        have hFMD : isFMD inst := by
          intro j k; rw [hb_const j]
          match k with
          | ⟨0, _⟩ => exact le_of_lt hb0a0
          | ⟨1, _⟩ => exact le_of_lt (hb12 ▸ hb1a1)
          | ⟨2, _⟩ => exact le_of_lt (hb02 ▸ hb2a2)
          | ⟨_ + 3, hk⟩ => omega
        rw [fmd_makespan inst hFMD τ, fmd_makespan inst hFMD σ', hb_const (τ (Fin.last 2)), hb_const (σ' (Fin.last 2))]
        exact le_refl _
      -- By FMD local optimality at p012, prefix (a0, a1) and (a1, a2) are sorted?
      -- Actually, every perm is feasible, so swapping (0,1) gives a0 ≤ a1 and swapping (1,2) gives a1 ≤ a2!
      have hle01 := hloc.2 0 1 (hall_feas _)
      have hle12 := hloc.2 1 2 (hall_feas _)
      rw [totalFlow3_eq, totalFlow3_eq] at hle01 hle12
      have hM01 : makespan inst p012 = makespan inst (p012.insertNeighbor 0 1) :=
        le_antisymm (hloc.1 _) (hall_feas _ p012)
      have hM12 : makespan inst p012 = makespan inst (p012.insertNeighbor 1 2) :=
        le_antisymm (hloc.1 _) (hall_feas _ p012)
      rw [hM01] at hle01; rw [hM12] at hle12
      have h01' := add_le_add_right hle01 (-(makespan inst (p012.insertNeighbor 0 1)))
      rw [add_assoc _ (makespan inst (p012.insertNeighbor 0 1)) _, add_right_neg, add_zero,
          add_assoc _ (makespan inst (p012.insertNeighbor 0 1)) _, add_right_neg, add_zero] at h01'
      have h12' := add_le_add_right hle12 (-(makespan inst (p012.insertNeighbor 1 2)))
      rw [add_assoc _ (makespan inst (p012.insertNeighbor 1 2)) _, add_right_neg, add_zero,
          add_assoc _ (makespan inst (p012.insertNeighbor 1 2)) _, add_right_neg, add_zero] at h12'
      have ha0_le_a1 : a0 ≤ a1 := by
        change a0 + a0 + b0 + b1 + rmax b0 a1 ≤ a1 + a1 + b1 + b0 + rmax b1 a0 at h01'
        rw [hb12, rmax_eq_right (le_of_lt (hb12 ▸ hb1a1)), rmax_eq_right (le_of_lt hb0a0)] at h01'
        have hre : ∀ u v s : R, u + u + s + v = (u + v + s) + u := by
          intro u v s
          rw [add_assoc (u + u) s v, add_comm s v, ← add_assoc (u + u) v s,
              add_assoc u u v, add_comm u (u + v), add_assoc (u + v) u s,
              add_comm u s, ← add_assoc (u + v) s u]
        rw [add_assoc (a0 + a0) b0 b0, hre a0 a1 (b0 + b0)] at h01'
        rw [add_assoc (a1 + a1) b0 b0, hre a1 a0 (b0 + b0), add_comm a1 a0] at h01'
        have h2 := add_le_add_left h01' (-(a0 + a1 + (b0 + b0)))
        rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
      have ha1_le_a2 : a1 ≤ a2 := by
        change a0 + a0 + b0 + b1 + rmax b0 a1 ≤ a0 + a0 + b0 + b2 + rmax b0 a2 at h12'
        rw [hb12, ← hb02, rmax_eq_right (le_of_lt (hb12 ▸ hb1a1)), rmax_eq_right (le_of_lt (hb02 ▸ hb2a2))] at h12'
        have h2 := add_le_add_left h12' (-(a0 + a0 + b0 + b0))
        rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
      have ha0_le_a2 : a0 ≤ a2 := le_trans ha0_le_a1 ha1_le_a2
      change a2 + a2 + b2 + b1 + rmax b2 a1 < a0 + a0 + b0 + b1 + rmax b0 a1 at hC12
      rw [hb12, ← hb02, rmax_eq_right (le_of_lt (hb12 ▸ hb1a1))] at hC12
      have hge : a0 + a0 + b0 + b0 + a1 ≤ a2 + a2 + b0 + b0 + a1 :=
        add_le_add_right (add_le_add_right (add_le_add_right (add_le_add ha0_le_a2 ha0_le_a2) b0) b0) a1
      exact not_le_of_lt hC12 hge
    · -- Case 3: UUV (a0 ≤ b0, a1 ≤ b1, b2 < a2, a0 ≤ a1)
      have ht1 : a0 < a2 + a1 - b2 := by
        have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
        have heq : a2 + a1 - b2 = a1 + (a2 - b2) := by
          simp only [sub_eq_add_neg]; rw [add_comm a2 a1, add_assoc]
        rw [heq]
        exact lt_of_le_of_lt ha01 (by have := add_lt_add_left h1 a1; rwa [add_zero] at this)
      have ht2 : a0 + a1 - b0 < a2 + a1 - b2 := by
        have hle1 : a0 + a1 - b0 ≤ a1 := hsub_le a0 b0 a1 ha0b0
        have hlt2 : a1 < a2 + a1 - b2 := by
          have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
          have heq : a2 + a1 - b2 = a1 + (a2 - b2) := by
            simp only [sub_eq_add_neg]; rw [add_comm a2 a1, add_assoc]
          rw [heq]; have := add_lt_add_left h1 a1; rwa [add_zero] at this
        exact lt_of_le_of_lt hle1 hlt2
      have ht3 : a0 + a1 + a2 - b0 - b1 ≤ a2 := by
        have h1 : a0 + a1 - b0 ≤ a1 := hsub_le a0 b0 a1 ha0b0
        have heq : a0 + a1 + a2 - b0 - b1 = (a0 + a1 - b0) + a2 - b1 := by
          simp only [sub_eq_add_neg]; rw [add_assoc (a0 + a1) a2 (-b0), add_comm a2 (-b0), ← add_assoc]
        rw [heq, sub_eq_add_neg]
        exact le_trans (add_le_add_right (add_le_add_right h1 a2) (-b1))
          (by rw [← sub_eq_add_neg]; exact hsub_le a1 b1 a2 ha1b1)
      -- Since t1(012) < t2(210) ≤ I3(210), t2(012) < t2(210) ≤ I3(210), and t3(012) ≤ a2 = t1(210) ≤ I3(210):
      -- Equality I3(012) = I3(210) forces I3(210) ≤ a2 (hence t2(210) ≤ a2 → a1 ≤ b2) AND t3(012) = a2 (hence a0 = b0, a1 = b1)!
      have hI210_ge_t2 : a2 + a1 - b2 ≤ idle3 inst p210 :=
        le_trans (le_rmax_right _ _) (le_rmax_left _ _)
      have hI210_ge_a2 : a2 ≤ idle3 inst p210 :=
        le_trans (le_rmax_left _ _) (le_rmax_left _ _)
      have hmax_lt : ∀ u v w : R, u < w → v < w → rmax u v < w := by
        intro u v w hu hv; unfold rmax; split <;> assumption
      have hlt12 : rmax a0 (a0 + a1 - b0) < idle3 inst p210 :=
        hmax_lt _ _ _ (lt_of_lt_of_le ht1 hI210_ge_t2) (lt_of_lt_of_le ht2 hI210_ge_t2)
      have ht3_eq : a0 + a1 + a2 - b0 - b1 = idle3 inst p210 := by
        by_cases heq : a0 + a1 + a2 - b0 - b1 = idle3 inst p210
        · exact heq
        · exfalso
          have hle := le_trans ht3 hI210_ge_a2
          have hlt3 : a0 + a1 + a2 - b0 - b1 < idle3 inst p210 :=
            lt_iff_le_not_le.mpr ⟨hle, fun hge => heq (le_antisymm hle hge)⟩
          exact lt_irrefl _ (hI_eq ▸ hmax_lt _ _ _ hlt12 hlt3)
      have hI210_le_a2 : idle3 inst p210 ≤ a2 := ht3_eq ▸ ht3
      have ha1_le_b2 : a1 ≤ b2 := by
        have hle := le_trans hI210_ge_t2 hI210_le_a2
        have h1 := add_le_add_right hle b2
        rw [sub_add_cancel] at h1
        have h2 := add_le_add_left h1 (-a2)
        rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
      have hb0_eq_a0 : a0 = b0 := by
        -- From a0 + a1 + a2 - b0 - b1 = a2 and a0 ≤ b0, a1 ≤ b1:
        have ht3_a2 : a0 + a1 + a2 - b0 - b1 = a2 := le_antisymm ht3 (ht3_eq.symm ▸ hI210_ge_a2)
        have hle_b0 : b0 ≤ a0 := by
          have h1 : a0 + a1 + a2 - b0 - b1 ≤ a0 + a2 - b0 := by
            have heq : a0 + a1 + a2 - b0 - b1 = (a1 - b1) + (a0 + a2 - b0) := by
              simp only [sub_eq_add_neg]
              rw [add_assoc a0 a1 a2, add_comm a1 a2, ← add_assoc a0 a2 a1,
                  add_assoc (a0 + a2) a1 (-b0), add_comm a1 (-b0), ← add_assoc (a0 + a2) (-b0) a1,
                  add_assoc (a0 + a2 + -b0) a1 (-b1), add_comm (a0 + a2 + -b0)]
            rw [heq]
            have h1b1 : a1 - b1 ≤ 0 := by
              have := add_le_add_right ha1b1 (-b1); rwa [add_right_neg, ← sub_eq_add_neg] at this
            have := add_le_add_right h1b1 (a0 + a2 - b0); rwa [zero_add] at this
          rw [ht3_a2] at h1
          have h2 := add_le_add_right h1 b0
          rw [sub_add_cancel] at h2
          have h3 := add_le_add_left h2 (-a2)
          rw [add_comm a0 a2, ← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h3
          exact h3
        exact le_antisymm ha0b0 hle_b0
      -- Now a0 = b0 ≤ a1 ≤ b2 < a2!
      -- C1+C2(012) = 2a0 + b0 + b1 + a1 = 3a0 + b1 + a1 ≤ 4a1 + b1 < 2a2 + 2b2 + b1 = C1+C2(210)!
      have hrm0 : rmax b0 a1 = a1 := rmax_eq_right (hb0_eq_a0 ▸ ha01)
      have hrm2 : rmax b2 a1 = b2 := rmax_eq_left ha1_le_b2
      rw [hrm0, hrm2] at hC12
      have hle_012 : a0 + a0 + b0 + b1 + a1 ≤ a2 + a2 + b2 + b1 + b2 := by
        have ha02 : a0 ≤ a2 := le_trans ha01 (le_trans ha1_le_b2 (le_of_lt hb2a2))
        have hb02 : b0 ≤ b2 := le_trans (hb0_eq_a0 ▸ ha01) ha1_le_b2
        exact add_le_add (add_le_add (add_le_add (add_le_add ha02 ha02) hb02) (le_refl b1)) ha1_le_b2
      exact not_le_of_lt hC12 hle_012
    · -- Case 4: UVV (a0 ≤ b0, b1 < a1, b2 < a2, b2 ≤ b1)
      have ht1 : a0 < a2 + a1 + a0 - b2 - b1 := by
        have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
        have h2 : 0 < a1 - b1 := sub_pos.mpr hb1a1
        have heq : a2 + a1 + a0 - b2 - b1 = a0 + ((a2 - b2) + (a1 - b1)) := by
          simp only [sub_eq_add_neg]
          rw [add_assoc (a2 + a1) a0 (-b2), add_comm a0 (-b2), ← add_assoc (a2 + a1) (-b2) a0,
              add_assoc (a2 + a1 + -b2) a0 (-b1), add_comm a0 (-b1), ← add_assoc,
              add_comm (a2 + a1 + -b2 + -b1) a0]
          congr 1
          rw [add_assoc a2 a1 (-b2), add_comm a1 (-b2), ← add_assoc a2 (-b2) a1, add_assoc]
        rw [heq]; have := add_lt_add_left (add_pos h1 h2) a0; rwa [add_zero] at this
      have ht2 : a0 + a1 - b0 < a2 + a1 - b2 := by
        have hle1 : a0 + a1 - b0 ≤ a1 := hsub_le a0 b0 a1 ha0b0
        have hlt2 : a1 < a2 + a1 - b2 := by
          have h1 : 0 < a2 - b2 := sub_pos.mpr hb2a2
          have heq : a2 + a1 - b2 = a1 + (a2 - b2) := by
            simp only [sub_eq_add_neg]; rw [add_comm a2 a1, add_assoc]
          rw [heq]; have := add_lt_add_left h1 a1; rwa [add_zero] at this
        exact lt_of_le_of_lt hle1 hlt2
      have ht3 : a0 + a1 + a2 - b0 - b1 ≤ a2 + a1 - b2 := by
        have h1 : a0 - b0 ≤ 0 := by
          have := add_le_add_right ha0b0 (-b0); rwa [add_right_neg, ← sub_eq_add_neg] at this
        have h2 : b2 - b1 ≤ 0 := by
          have := add_le_add_right hb21 (-b1); rwa [add_right_neg, ← sub_eq_add_neg] at this
        have heq : a0 + a1 + a2 - b0 - b1 = (a2 + a1 - b2) + ((a0 - b0) + (b2 - b1)) := by
          simp only [sub_eq_add_neg]
          have hc : (-b2) + ((a0 + -b0) + (b2 + -b1)) = a0 + -b0 + -b1 := by
            rw [add_comm (a0 + -b0) (b2 + -b1), ← add_assoc (-b2) (b2 + -b1),
                ← add_assoc (-b2) b2 (-b1), add_left_neg, zero_add, add_comm (-b1)]
          rw [add_assoc (a2 + a1) (-b2), hc, add_comm a2 a1]
          rw [← add_assoc (a1 + a2) (a0 + -b0) (-b1), ← add_assoc (a1 + a2) a0 (-b0),
              add_comm (a1 + a2) a0, ← add_assoc a0 a1 a2]
        rw [heq]
        have hle0 : (a0 - b0) + (b2 - b1) ≤ 0 := by
          have := add_le_add h1 h2; rwa [zero_add] at this
        have := add_le_add_left hle0 (a2 + a1 - b2); rwa [add_zero] at this
      have hI210_ge_t2 : a2 + a1 - b2 ≤ idle3 inst p210 :=
        le_trans (le_rmax_right _ _) (le_rmax_left _ _)
      have hI210_ge_t3 : a2 + a1 + a0 - b2 - b1 ≤ idle3 inst p210 :=
        le_rmax_right _ _
      have hmax_lt : ∀ u v w : R, u < w → v < w → rmax u v < w := by
        intro u v w hu hv; unfold rmax; split <;> assumption
      have hlt12 : rmax a0 (a0 + a1 - b0) < idle3 inst p210 :=
        hmax_lt _ _ _ (lt_of_lt_of_le ht1 hI210_ge_t3) (lt_of_lt_of_le ht2 hI210_ge_t2)
      have ht3_eq : a0 + a1 + a2 - b0 - b1 = idle3 inst p210 := by
        by_cases heq : a0 + a1 + a2 - b0 - b1 = idle3 inst p210
        · exact heq
        · exfalso
          have hle := le_trans ht3 hI210_ge_t2
          have hlt3 : a0 + a1 + a2 - b0 - b1 < idle3 inst p210 :=
            lt_iff_le_not_le.mpr ⟨hle, fun hge => heq (le_antisymm hle hge)⟩
          exact lt_irrefl _ (hI_eq ▸ hmax_lt _ _ _ hlt12 hlt3)
      have hI210_le_t2 : idle3 inst p210 ≤ a2 + a1 - b2 := ht3_eq ▸ ht3
      -- From t3(210) ≤ idle3(210) ≤ t2(210), we get a0 ≤ b1!
      have ha0_le_b1 : a0 ≤ b1 := by
        have hle := le_trans hI210_ge_t3 hI210_le_t2
        have h1 : a2 + a1 + a0 - b2 - b1 = (a2 + a1 - b2) + (a0 - b1) := by
          simp only [sub_eq_add_neg]; rw [add_assoc (a2 + a1) a0 (-b2), add_comm a0 (-b2), ← add_assoc, add_assoc]
        rw [h1] at hle
        have h2 := add_le_add_left hle (-(a2 + a1 - b2))
        rw [← add_assoc, add_left_neg, zero_add] at h2
        have h3 := add_le_add_right h2 b1
        rwa [sub_add_cancel, zero_add] at h3
      -- From ht3_eq and ht3: a0 = b0 and b1 = b2!
      have hb0_eq_a0_and_b1_eq_b2 : a0 = b0 ∧ b2 = b1 := by
        have hsum_eq : (a0 - b0) + (b2 - b1) = 0 := by
          have ht3_t2 : a0 + a1 + a2 - b0 - b1 = a2 + a1 - b2 := le_antisymm ht3 (ht3_eq.symm ▸ hI210_ge_t2)
          have heq : a0 + a1 + a2 - b0 - b1 = (a2 + a1 - b2) + ((a0 - b0) + (b2 - b1)) := by
            simp only [sub_eq_add_neg]
            have hc : (-b2) + ((a0 + -b0) + (b2 + -b1)) = a0 + -b0 + -b1 := by
              rw [add_comm (a0 + -b0) (b2 + -b1), ← add_assoc (-b2) (b2 + -b1),
                  ← add_assoc (-b2) b2 (-b1), add_left_neg, zero_add, add_comm (-b1)]
            rw [add_assoc (a2 + a1) (-b2), hc, add_comm a2 a1]
            rw [← add_assoc (a1 + a2) (a0 + -b0) (-b1), ← add_assoc (a1 + a2) a0 (-b0),
                add_comm (a1 + a2) a0, ← add_assoc a0 a1 a2]
          rw [heq] at ht3_t2
          exact add_left_cancel (a := a2 + a1 - b2) (ht3_t2.trans (add_zero _).symm)
        have h1 : a0 - b0 ≤ 0 := by
          have := add_le_add_right ha0b0 (-b0); rwa [add_right_neg, ← sub_eq_add_neg] at this
        have h2 : b2 - b1 ≤ 0 := by
          have := add_le_add_right hb21 (-b1); rwa [add_right_neg, ← sub_eq_add_neg] at this
        have ha0b0_eq : a0 - b0 = 0 := by
          apply le_antisymm h1
          have := add_le_add_left h2 (a0 - b0)
          rwa [hsum_eq, add_zero] at this
        have hb2b1_eq : b2 - b1 = 0 := by
          rw [ha0b0_eq, zero_add] at hsum_eq; exact hsum_eq
        constructor
        · have h := congrArg (· + b0) ha0b0_eq; dsimp only at h; rwa [sub_add_cancel, zero_add] at h
        · have h := congrArg (· + b1) hb2b1_eq; dsimp only at h; rwa [sub_add_cancel, zero_add] at h
      -- Now a0 = b0 ≤ b2 = b1 < a1, a2!
      -- C1+C2(012) = 2a0 + b0 + b1 + a1 ≤ 2a2 + b2 + b1 + a1 = C1+C2(210), contradicting hC12!
      obtain ⟨ha0_eq_b0, hb2_eq_b1⟩ := hb0_eq_a0_and_b1_eq_b2
      have hrm0 : rmax b0 a1 = a1 := rmax_eq_right (le_trans (ha0_eq_b0 ▸ ha0_le_b1) (le_of_lt hb1a1))
      have hrm2 : rmax b2 a1 = a1 := rmax_eq_right (le_of_lt (hb2_eq_b1 ▸ hb1a1))
      rw [hrm0, hrm2] at hC12
      have ha0_le_a2 : a0 ≤ a2 := le_trans ha0_le_b1 (hb2_eq_b1 ▸ le_of_lt hb2a2)
      have hb0_le_b2 : b0 ≤ b2 := ha0_eq_b0 ▸ (hb2_eq_b1 ▸ ha0_le_b1)
      have hle_012 : a0 + a0 + b0 + b1 + a1 ≤ a2 + a2 + b2 + b1 + a1 :=
        add_le_add (add_le_add (add_le_add (add_le_add ha0_le_a2 ha0_le_a2) hb0_le_b2) (le_refl b1)) (le_refl a1)
      exact not_le_of_lt hC12 hle_012

end GeneralN3

end FlowshopBounds
