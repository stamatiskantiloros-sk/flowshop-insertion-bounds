/-
  FlowshopBounds/Prop2.lean
  Theorem 2: Four-parameter generalization of Proposition 2 over any LinearOrderedCommRing R:
  0 < b2 = b4 < b3 < b1 ≤ z < c < x < y, with g = c - z, h = x - c, m = y - x, h ≤ m.
  - Exact F(q) - F(3214) for all feasible insertion neighbors of 1324 and 3214
  - 3214 is a makespan-preserving insertion-local minimum (strict iff h < m)
  - 3412 is the unique global lexicographic optimum with exact gap F(3214) - F(3412) = 2 * h
  - All-paths minimax escape rise = Hajek depth = m - h (attained by 3214 → 3142 → 3412)
-/
import FlowshopBounds.FMD

namespace FlowshopBounds

section Prop2

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

/-- Helper to construct a permutation of `Fin 4` from 4 distinct values `(p0, p1, p2, p3)`. -/
def perm4 (p0 p1 p2 p3 : Fin 4) (q0 q1 q2 q3 : Fin 4)
    (hl : ∀ i : Fin 4,
      (match (match i.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3).val with
        | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3) = i)
    (hr : ∀ i : Fin 4,
      (match (match i.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3).val with
        | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3) = i) : Perm 4 where
  toFun i := match i.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
  invFun i := match i.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3
  left_inv := hl
  right_inv := hr

-- 0-indexed jobs: job 1 = 0, job 2 = 1, job 3 = 2, job 4 = 3
def ord1324 : Perm 4 := perm4 0 2 1 3 0 2 1 3 (by decide) (by decide)
def ord3214 : Perm 4 := perm4 2 1 0 3 2 1 0 3 (by decide) (by decide)
def ord3412 : Perm 4 := perm4 2 3 0 1 2 3 0 1 (by decide) (by decide)
def ord3142 : Perm 4 := perm4 2 0 3 1 1 3 0 2 (by decide) (by decide)
def ord1342 : Perm 4 := perm4 0 2 3 1 0 3 1 2 (by decide) (by decide)
def ord3124 : Perm 4 := perm4 2 0 1 3 1 2 0 3 (by decide) (by decide)
def ord2314 : Perm 4 := perm4 1 2 0 3 2 0 1 3 (by decide) (by decide)
def ord2134 : Perm 4 := perm4 1 0 2 3 1 0 2 3 (by decide) (by decide)

/-- The four-parameter FMD instance (0-indexed: job 1 = 0, job 2 = 1, job 3 = 2, job 4 = 3). -/
def prop2Inst (b2 b3 b1 z c x y : R) : FlowShop R 4 where
  a j := match j.val with | 0 => y | 1 => x | 2 => z | _ => c
  b j := match j.val with | 0 => b1 | 1 => b2 | 2 => b3 | _ => b2

theorem prop2_isFMD {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y) :
    isFMD (prop2Inst b2 b3 b1 z c x y) := by
  intro j k
  have hb21 : b2 ≤ b1 := le_trans (le_of_lt hb23) (le_of_lt hb31)
  have hb3z : b3 ≤ z := le_trans (le_of_lt hb31) hb1z
  have hb2z : b2 ≤ z := le_trans hb21 hb1z
  have hzc' : z ≤ c := le_of_lt hzc
  have hzx' : z ≤ x := le_trans hzc' (le_of_lt hcx)
  have hzy' : z ≤ y := le_trans hzx' (le_of_lt hxy)
  have hb_le_z : (prop2Inst b2 b3 b1 z c x y).b j ≤ z := by
    match j with
    | ⟨0, _⟩ => exact hb1z
    | ⟨1, _⟩ => exact hb2z
    | ⟨2, _⟩ => exact hb3z
    | ⟨3, _⟩ => exact hb2z
  have hz_le_a : z ≤ (prop2Inst b2 b3 b1 z c x y).a k := by
    match k with
    | ⟨0, _⟩ => exact hzy'
    | ⟨1, _⟩ => exact hzx'
    | ⟨2, _⟩ => exact le_refl z
    | ⟨3, _⟩ => exact hzc'
  exact le_trans hb_le_z hz_le_a

/-- Explicit closed-form flow time for any 4-job FMD permutation `π`. -/
theorem fmd_totalFlow_4 (inst : FlowShop R 4) (hFMD : isFMD inst) (π : Perm 4) :
    totalFlow inst π =
      natCast 4 * inst.a (π 0) + natCast 3 * inst.a (π 1) +
      natCast 2 * inst.a (π 2) + inst.a (π 3) + sumFin inst.b := by
  rw [fmd_totalFlow inst hFMD π]
  congr 1
  simp only [sumFin_succ, sumFin_zero, zero_add]
  change natCast 4 * inst.a (π 0) + natCast 3 * inst.a (π 1) +
      natCast 2 * inst.a (π 2) + natCast 1 * inst.a (π 3) = _
  have h1 : (natCast 1 : R) * inst.a (π 3) = inst.a (π 3) := by
    rw [natCast_succ, natCast_zero, zero_add, one_mul]
  rw [h1]

/-- Exact feasibility characterization in `prop2Inst`: `π` is makespan-optimal iff `π 3 = 1` or `π 3 = 3`
    (i.e. ends in job `2` or job `4`). -/
theorem prop2_makespanOptimal_iff {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y)
    (π : Perm 4) :
    isMakespanOptimal (prop2Inst b2 b3 b1 z c x y) π ↔ π 3 = 1 ∨ π 3 = 3 := by
  have hFMD := prop2_isFMD hb23 hb31 hb1z hzc hcx hxy
  rw [fmd_makespanOptimal_iff (prop2Inst b2 b3 b1 z c x y) hFMD π]
  constructor
  · intro hmin
    have hle := hmin 1
    change (prop2Inst b2 b3 b1 z c x y).b (π 3) ≤ b2 at hle
    match h : π 3 with
    | ⟨0, _⟩ =>
      rw [h] at hle; change b1 ≤ b2 at hle
      exact absurd (lt_trans hb23 hb31) (fun hlt => not_le_of_lt hlt hle)
    | ⟨1, _⟩ => exact Or.inl rfl
    | ⟨2, _⟩ =>
      rw [h] at hle; change b3 ≤ b2 at hle
      exact absurd hb23 (fun hlt => not_le_of_lt hlt hle)
    | ⟨3, _⟩ => exact Or.inr rfl
  · rintro (h | h) j
    · change (prop2Inst b2 b3 b1 z c x y).b (π 3) ≤ _
      rw [h]
      match j with
      | ⟨0, _⟩ => exact le_trans (le_of_lt hb23) (le_of_lt hb31)
      | ⟨1, _⟩ => exact le_refl b2
      | ⟨2, _⟩ => exact le_of_lt hb23
      | ⟨3, _⟩ => exact le_refl b2
    · change (prop2Inst b2 b3 b1 z c x y).b (π 3) ≤ _
      rw [h]
      match j with
      | ⟨0, _⟩ => exact le_trans (le_of_lt hb23) (le_of_lt hb31)
      | ⟨1, _⟩ => exact le_refl b2
      | ⟨2, _⟩ => exact le_of_lt hb23
      | ⟨3, _⟩ => exact le_refl b2

/-- Helper for linear combinations in a `LinearOrderedCommRing`:
    `natCast 4 * a + natCast 3 * b + natCast 2 * c + d` differences. -/
theorem natCast_2 : (natCast 2 : R) = 1 + 1 := by
  rw [natCast_succ, natCast_succ, natCast_zero, zero_add]

theorem natCast_3 : (natCast 3 : R) = 1 + 1 + 1 := by
  rw [natCast_succ, natCast_2]

theorem natCast_4 : (natCast 4 : R) = 1 + 1 + 1 + 1 := by
  rw [natCast_succ, natCast_3]

/-- Theorem 2 (Part 3): Exact suboptimality gap `F(3214) - F(3412) = 2 * (x - c)`. -/
theorem theorem2_exact_gap {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y) :
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 -
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3412 =
    natCast 2 * (x - c) := by
  have hFMD := prop2_isFMD hb23 hb31 hb1z hzc hcx hxy
  rw [fmd_totalFlow_4 _ hFMD ord3214, fmd_totalFlow_4 _ hFMD ord3412]
  change (natCast 4 * z + natCast 3 * x + natCast 2 * y + c + sumFin (prop2Inst b2 b3 b1 z c x y).b) -
         (natCast 4 * z + natCast 3 * c + natCast 2 * y + x + sumFin (prop2Inst b2 b3 b1 z c x y).b) =
         natCast 2 * (x - c)
  -- Prove by adding RHS + F(3412) = F(3214)
  apply add_right_cancel (c := natCast 4 * z + natCast 3 * c + natCast 2 * y + x + sumFin (prop2Inst b2 b3 b1 z c x y).b)
  rw [sub_add_cancel]
  -- Show natCast 2 * (x - c) + (4z + 3c + 2y + x + Sb) = 4z + 3x + 2y + c + Sb
  have h3x : natCast 2 * (x - c) + (natCast 3 * c + x) = natCast 3 * x + c := by
    rw [mul_sub, natCast_2, natCast_3]
    simp only [right_distrib, one_mul, sub_eq_add_neg]
    -- (x + x + -(c + c)) + (c + c + c + x) = (x + x + x) + c
    have hc : (-(c + c)) + (c + c + c) = c := by
      rw [← add_assoc, add_left_neg, zero_add]
    calc (x + x + -(c + c)) + (c + c + c + x)
        = (x + x + -(c + c)) + (x + (c + c + c)) := by rw [add_comm (c + c + c) x]
      _ = (x + x) + (-(c + c) + (x + (c + c + c))) := by rw [add_assoc]
      _ = (x + x) + (x + (-(c + c) + (c + c + c))) := by
            congr 1; rw [← add_assoc, add_comm (-(c + c)) x, add_assoc]
      _ = (x + x) + (x + c) := by rw [hc]
      _ = x + x + x + c := by rw [← add_assoc]
  let S := sumFin (prop2Inst b2 b3 b1 z c x y).b
  symm
  calc natCast 2 * (x - c) + (natCast 4 * z + natCast 3 * c + natCast 2 * y + x + S)
      = natCast 4 * z + natCast 2 * y + (natCast 2 * (x - c) + (natCast 3 * c + x)) + S := by
        rw [add_assoc (natCast 4 * z) (natCast 3 * c) (natCast 2 * y),
            add_comm (natCast 3 * c) (natCast 2 * y),
            ← add_assoc (natCast 4 * z) (natCast 2 * y) (natCast 3 * c),
            add_assoc (natCast 4 * z + natCast 2 * y) (natCast 3 * c) x,
            ← add_assoc (natCast 2 * (x - c)) (natCast 4 * z + natCast 2 * y + (natCast 3 * c + x)) S]
        congr 1
        rw [add_comm (natCast 2 * (x - c)) (natCast 4 * z + natCast 2 * y + (natCast 3 * c + x)),
            add_assoc (natCast 4 * z + natCast 2 * y) (natCast 3 * c + x) (natCast 2 * (x - c)),
            add_comm (natCast 3 * c + x) (natCast 2 * (x - c))]
    _ = natCast 4 * z + natCast 2 * y + (natCast 3 * x + c) + S := by rw [h3x]
    _ = natCast 4 * z + natCast 3 * x + natCast 2 * y + c + S := by
        congr 1
        rw [add_assoc (natCast 4 * z), add_comm (natCast 2 * y) (natCast 3 * x + c),
            ← add_assoc, ← add_assoc, add_assoc (natCast 4 * z + natCast 3 * x),
            add_comm c (natCast 2 * y), ← add_assoc]

/-- Theorem 2 (Key exit offset): `F(3142) - F(3214) = (y - x) - (x - c) = m - h`. -/
theorem theorem2_exit_offset {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y) :
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3142 -
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 =
    (y - x) - (x - c) := by
  have hFMD := prop2_isFMD hb23 hb31 hb1z hzc hcx hxy
  rw [fmd_totalFlow_4 _ hFMD ord3142, fmd_totalFlow_4 _ hFMD ord3214]
  change (natCast 4 * z + natCast 3 * y + natCast 2 * c + x + sumFin (prop2Inst b2 b3 b1 z c x y).b) -
         (natCast 4 * z + natCast 3 * x + natCast 2 * y + c + sumFin (prop2Inst b2 b3 b1 z c x y).b) =
         (y - x) - (x - c)
  apply add_right_cancel (c := natCast 4 * z + natCast 3 * x + natCast 2 * y + c + sumFin (prop2Inst b2 b3 b1 z c x y).b)
  rw [sub_add_cancel]
  have hcore : ((y - x) - (x - c)) + (natCast 3 * x + natCast 2 * y + c) =
      natCast 3 * y + natCast 2 * c + x := by
    rw [natCast_3, natCast_2]
    simp only [right_distrib, one_mul, sub_eq_add_neg, neg_add, neg_neg]
    -- (y + -x + (-x + c)) + (x + x + x + (y + y) + c) = (y + y + y) + (c + c) + x
    have hx : (-x + -x) + (x + x + x) = x := by
      have h1 : (-x + -x) + (x + x) = 0 := by
        rw [add_assoc (-x) (-x) (x + x), ← add_assoc (-x) x x, add_left_neg, zero_add, add_left_neg]
      rw [← add_assoc (-x + -x) (x + x) x, h1, zero_add]
    calc (y + -x + (-x + c)) + (x + x + x + (y + y) + c)
        = (y + (y + y)) + (c + c) + ((-x + -x) + (x + x + x)) := by
          -- group y's, c's, x's
          have h1 : y + -x + (-x + c) = y + c + (-x + -x) := by
            rw [add_assoc y (-x) (-x + c), ← add_assoc (-x) (-x) c,
                add_comm (-x + -x) c, ← add_assoc y c]
          have h2 : x + x + x + (y + y) + c = (y + y) + c + (x + x + x) := by
            rw [add_comm (x + x + x) (y + y), add_assoc (y + y) (x + x + x) c,
                add_comm (x + x + x) c, ← add_assoc]
          rw [h1, h2]
          -- (y + c + X1) + ((y+y) + c + X2) = (y + (y+y)) + (c + c) + (X1 + X2)
          have hpair : ∀ a1 b1 c1 a2 b2 c2 : R,
              (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
            intro a1 b1 c1 a2 b2 c2
            rw [add_assoc (a1 + b1) c1, ← add_assoc c1 (a2 + b2) c2,
                add_comm c1 (a2 + b2), add_assoc (a2 + b2) c1 c2,
                ← add_assoc (a1 + b1) (a2 + b2),
                add_assoc a1 b1 (a2 + b2), ← add_assoc b1 a2 b2,
                add_comm b1 a2, add_assoc a2 b1 b2, ← add_assoc a1 a2]
          exact hpair y c (-x + -x) (y + y) c (x + x + x)
      _ = y + y + y + (c + c) + x := by rw [hx, ← add_assoc y y y]
  let S := sumFin (prop2Inst b2 b3 b1 z c x y).b
  symm
  calc ((y - x) - (x - c)) + (natCast 4 * z + natCast 3 * x + natCast 2 * y + c + S)
      = natCast 4 * z + (((y - x) - (x - c)) + (natCast 3 * x + natCast 2 * y + c)) + S := by
        rw [add_assoc (natCast 4 * z) (natCast 3 * x), add_assoc (natCast 4 * z) (natCast 3 * x + natCast 2 * y),
            ← add_assoc ((y - x) - (x - c)), add_comm ((y - x) - (x - c)) (natCast 4 * z + _),
            add_assoc (natCast 4 * z), add_comm (natCast 3 * x + natCast 2 * y + c) ((y - x) - (x - c)),
            ← add_assoc]
    _ = natCast 4 * z + (natCast 3 * y + natCast 2 * c + x) + S := by rw [hcore]
    _ = natCast 4 * z + natCast 3 * y + natCast 2 * c + x + S := by
        simp only [add_assoc]

/-- Theorem 2 (Part 4: All-paths minimax escape rise):
    In the 4-parameter family with `h = x - c ≤ y - x = m`, for EVERY feasible permutation `p`
    ending in job `4` (`p 3 = 3`) and EVERY feasible insertion neighbor `q = p.insertNeighbor i j`
    ending in job `2` (`q 3 = 1`), EITHER `F(p) ≥ F(3214) + (m - h)` OR `F(q) ≥ F(3214) + (m - h)`.
    Consequently, EVERY makespan-preserving insertion path from `3214` to any strictly better
    feasible schedule (including `3412`) reaches peak cost at least `F(3214) + (m - h)`. -/
theorem theorem2_transition_barrier {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y)
    (_hmh : x - c ≤ y - x)
    (p : Perm 4) (hp4 : p 3 = 3)
    (i j : Fin 4) (hq2 : (p.insertNeighbor i j) 3 = 1) :
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) ≤
      totalFlow (prop2Inst b2 b3 b1 z c x y) p ∨
    totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) ≤
      totalFlow (prop2Inst b2 b3 b1 z c x y) (p.insertNeighbor i j) := by
  have hFMD := prop2_isFMD hb23 hb31 hb1z hzc hcx hxy
  -- Evaluate insertPos i j 3: the job landing at position 3 is `p (insertPos i j 3) = 1`.
  -- Either i = 3 (job 4 moved out of position 3, so p 2 = 1 → p ends in 24 → p ∈ {3124, 1324}),
  -- OR j = 3 (job 2 moved to position 3, so q 2 = p 3 = 3 → q ends in 42 → q ∈ {3142, 1342}).
  let q := p.insertNeighbor i j
  have hcase : p 2 = 1 ∨ q 2 = 3 := by
    have hpos : ∀ a b : Fin 4, Perm.insertPos a b 3 = 2 ∨ (a ≠ 3 ∧ b = 3) ∨ Perm.insertPos a b 3 = 3 := by
      decide
    rcases hpos i j with h2 | ⟨hi3, hj3⟩ | h3
    · left
      have : q 3 = p (Perm.insertPos i j 3) := rfl
      rw [h2] at this
      exact this.symm.trans hq2
    · right
      have hq2' : q 2 = p (Perm.insertPos i j 2) := rfl
      have hpos2 : ∀ a : Fin 4, a ≠ 3 → Perm.insertPos a 3 2 = 3 := by decide
      rw [hq2', hj3, hpos2 i hi3, hp4]
    · exfalso
      have : q 3 = p (Perm.insertPos i j 3) := rfl
      rw [h3, hp4] at this
      have h13 : (1 : Fin 4) = 3 := hq2.symm.trans this
      exact absurd h13 (by decide)
  -- Helper: any permutation ending in `4` with `p 2 = 1` has `F(p) ≥ F(3124) = F(3214) + (y - x) ≥ F(3214) + (m - h)`
  -- Any permutation ending in `2` with `q 2 = 3` has `F(q) ≥ F(3142) = F(3214) + (m - h)`
  rcases hcase with hp2 | hq2_3
  · left
    -- Since p 3 = 3 and p 2 = 1, {p 0, p 1} = {0, 2}, so a(p 0) + a(p 1) = y + z and a(p 0) ≥ z.
    -- Thus 4 a(p 0) + 3 a(p 1) = a(p 0) + 3(y + z) ≥ 4z + 3y.
    have hp01 : (p 0 = 2 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ p 1 = 2) := by
      have h03 : p 0 ≠ 3 := fun h => by have := p.injective (h.trans hp4.symm); exact absurd this (by decide)
      have h01 : p 0 ≠ 1 := fun h => by have := p.injective (h.trans hp2.symm); exact absurd this (by decide)
      have h13 : p 1 ≠ 3 := fun h => by have := p.injective (h.trans hp4.symm); exact absurd this (by decide)
      have h11 : p 1 ≠ 1 := fun h => by have := p.injective (h.trans hp2.symm); exact absurd this (by decide)
      have h01ne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
      match h0 : p 0, h1 : p 1 with
      | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inr ⟨rfl, rfl⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) h01ne
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd (h0.trans h1.symm) h01ne
      | ⟨1, _⟩, _ => exact absurd h0 h01
      | ⟨3, _⟩, _ => exact absurd h0 h03
      | ⟨_ + 4, hk⟩, _ => omega
      | _, ⟨1, _⟩ => exact absurd h1 h11
      | _, ⟨3, _⟩ => exact absurd h1 h13
      | _, ⟨_ + 4, hk⟩ => omega
    have h3124 : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) ≤
        totalFlow (prop2Inst b2 b3 b1 z c x y) ord3124 := by
      have hxc_pos : 0 ≤ x - c := sub_nonneg.mpr (le_of_lt hcx)
      have hle_step : (y - x) - (x - c) ≤ y - x := by
        rw [← sub_nonneg]
        have heq : (y - x) - ((y - x) - (x - c)) = x - c := by
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          rw [← add_assoc (y + -x) (-y + x) (x + -c)]
          have h0 : (y + -x) + (-y + x) = 0 := by
            rw [add_assoc y (-x) (-y + x), add_comm (-y) x, ← add_assoc (-x) x (-y),
                add_left_neg, zero_add, add_right_neg]
          rw [h0, zero_add]
        rw [heq]; exact hxc_pos
      have h3124_eq : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + (y - x) =
          totalFlow (prop2Inst b2 b3 b1 z c x y) ord3124 := by
        rw [fmd_totalFlow_4 _ hFMD ord3214, fmd_totalFlow_4 _ hFMD ord3124]
        change (natCast 4 * z + natCast 3 * x + natCast 2 * y + c + sumFin (prop2Inst b2 b3 b1 z c x y).b) + (y - x) =
               natCast 4 * z + natCast 3 * y + natCast 2 * x + c + sumFin (prop2Inst b2 b3 b1 z c x y).b
        have hcore : (natCast 3 * x + natCast 2 * y) + (y - x) = natCast 3 * y + natCast 2 * x := by
          rw [natCast_3, natCast_2]
          simp only [right_distrib, one_mul, sub_eq_add_neg]
          have hx : (x + x + x) + -x = x + x := by rw [add_assoc (x + x) x (-x), add_right_neg, add_zero]
          calc x + x + x + (y + y) + (y + -x)
              = ((x + x + x) + -x) + (y + y + y) := by
                rw [add_assoc (x + x + x) (y + y) (y + -x),
                    ← add_assoc (y + y) y (-x), add_comm (y + y + y) (-x),
                    ← add_assoc (x + x + x) (-x) (y + y + y)]
            _ = y + y + y + (x + x) := by rw [hx, add_comm]
        let S := sumFin (prop2Inst b2 b3 b1 z c x y).b
        calc natCast 4 * z + natCast 3 * x + natCast 2 * y + c + S + (y - x)
            = natCast 4 * z + ((natCast 3 * x + natCast 2 * y) + (y - x)) + c + S := by
              rw [add_assoc (natCast 4 * z) (natCast 3 * x) (natCast 2 * y)]
              rw [add_assoc (natCast 4 * z + (natCast 3 * x + natCast 2 * y)) c S]
              rw [add_assoc (natCast 4 * z + (natCast 3 * x + natCast 2 * y)) (c + S) (y - x)]
              rw [add_comm (c + S) (y - x)]
              rw [← add_assoc (natCast 4 * z + (natCast 3 * x + natCast 2 * y)) (y - x) (c + S)]
              rw [add_assoc (natCast 4 * z) (natCast 3 * x + natCast 2 * y) (y - x)]
              rw [← add_assoc _ c S]
          _ = natCast 4 * z + (natCast 3 * y + natCast 2 * x) + c + S := by rw [hcore]
          _ = natCast 4 * z + natCast 3 * y + natCast 2 * x + c + S := by simp only [add_assoc]
      rw [← h3124_eq]
      exact add_le_add_left hle_step _
    apply le_trans h3124
    rcases hp01 with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · have heq : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3124 =
          totalFlow (prop2Inst b2 b3 b1 z c x y) p := by
        rw [fmd_totalFlow_4 _ hFMD ord3124, fmd_totalFlow_4 _ hFMD p, hp0, hp1, hp2, hp4]
        rfl
      rw [heq]; exact le_refl _
    · -- p = 1324, and F(3124) ≤ F(1324) since z ≤ y
      rw [fmd_totalFlow_4 _ hFMD ord3124, fmd_totalFlow_4 _ hFMD p, hp0, hp1, hp2, hp4]
      change natCast 4 * z + natCast 3 * y + natCast 2 * x + c + sumFin (prop2Inst b2 b3 b1 z c x y).b ≤
             natCast 4 * y + natCast 3 * z + natCast 2 * x + c + sumFin (prop2Inst b2 b3 b1 z c x y).b
      apply add_le_add_right; apply add_le_add_right; apply add_le_add_right
      -- 4z + 3y ≤ 4y + 3z ↔ z ≤ y
      have hzy : z ≤ y := le_trans (le_of_lt hzc) (le_trans (le_of_lt hcx) (le_of_lt hxy))
      rw [natCast_4, natCast_3]
      simp only [right_distrib, one_mul]
      have hcomm : (z + z + z + z) + (y + y + y) = (z + z + z + (y + y + y)) + z := by
        rw [add_assoc (z + z + z) z (y + y + y), add_comm z (y + y + y), ← add_assoc]
      have hcomm2 : (y + y + y + y) + (z + z + z) = (z + z + z + (y + y + y)) + y := by
        rw [add_assoc (y + y + y) y (z + z + z), add_comm y (z + z + z),
            ← add_assoc (y + y + y) (z + z + z) y, add_comm (y + y + y) (z + z + z)]
      rw [hcomm, hcomm2]
      exact add_le_add_left hzy _
  · right
    -- q 3 = 1 and q 2 = 3, so {q 0, q 1} = {0, 2} → q ∈ {3142, 1342}
    have hq01 : (q 0 = 2 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 2) := by
      have h03 : q 0 ≠ 3 := fun h => by have := q.injective (h.trans hq2_3.symm); exact absurd this (by decide)
      have h01 : q 0 ≠ 1 := fun h => by have := q.injective (h.trans hq2.symm); exact absurd this (by decide)
      have h13 : q 1 ≠ 3 := fun h => by have := q.injective (h.trans hq2_3.symm); exact absurd this (by decide)
      have h11 : q 1 ≠ 1 := fun h => by have := q.injective (h.trans hq2.symm); exact absurd this (by decide)
      have h01ne : q 0 ≠ q 1 := fun h => absurd (q.injective h) (by decide)
      match h0 : q 0, h1 : q 1 with
      | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inr ⟨rfl, rfl⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) h01ne
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd (h0.trans h1.symm) h01ne
      | ⟨1, _⟩, _ => exact absurd h0 h01
      | ⟨3, _⟩, _ => exact absurd h0 h03
      | ⟨_ + 4, hk⟩, _ => omega
      | _, ⟨1, _⟩ => exact absurd h1 h11
      | _, ⟨3, _⟩ => exact absurd h1 h13
      | _, ⟨_ + 4, hk⟩ => omega
    have h3142_eq : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) =
        totalFlow (prop2Inst b2 b3 b1 z c x y) ord3142 := by
      rw [← theorem2_exit_offset hb23 hb31 hb1z hzc hcx hxy, add_comm, sub_add_cancel]
    rw [h3142_eq]
    rcases hq01 with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
    · have heq : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3142 =
          totalFlow (prop2Inst b2 b3 b1 z c x y) q := by
        rw [fmd_totalFlow_4 _ hFMD ord3142, fmd_totalFlow_4 _ hFMD q, hq0, hq1, hq2_3, hq2]
        rfl
      rw [heq]; exact le_refl _
    · rw [fmd_totalFlow_4 _ hFMD ord3142, fmd_totalFlow_4 _ hFMD q, hq0, hq1, hq2_3, hq2]
      change natCast 4 * z + natCast 3 * y + natCast 2 * c + x + sumFin (prop2Inst b2 b3 b1 z c x y).b ≤
             natCast 4 * y + natCast 3 * z + natCast 2 * c + x + sumFin (prop2Inst b2 b3 b1 z c x y).b
      apply add_le_add_right; apply add_le_add_right; apply add_le_add_right
      have hzy : z ≤ y := le_trans (le_of_lt hzc) (le_trans (le_of_lt hcx) (le_of_lt hxy))
      rw [natCast_4, natCast_3]
      simp only [right_distrib, one_mul]
      have hcomm : (z + z + z + z) + (y + y + y) = (z + z + z + (y + y + y)) + z := by
        rw [add_assoc (z + z + z) z (y + y + y), add_comm z (y + y + y), ← add_assoc]
      have hcomm2 : (y + y + y + y) + (z + z + z) = (z + z + z + (y + y + y)) + y := by
        rw [add_assoc (y + y + y) y (z + z + z), add_comm y (z + z + z),
            ← add_assoc (y + y + y) (z + z + z) y, add_comm (y + y + y) (z + z + z)]
      rw [hcomm, hcomm2]
      exact add_le_add_left hzy _

/-- Theorem 2 (Part 2): `3214` is a makespan-preserving insertion-local minimum whenever `h ≤ m`. -/
theorem theorem2_3214_localMin {b2 b3 b1 z c x y : R}
    (hb23 : b2 < b3) (hb31 : b3 < b1) (hb1z : b1 ≤ z)
    (hzc : z < c) (hcx : c < x) (hxy : x < y)
    (hmh : x - c ≤ y - x) :
    isInsertLocalMin (prop2Inst b2 b3 b1 z c x y) ord3214 := by
  have hFMD := prop2_isFMD hb23 hb31 hb1z hzc hcx hxy
  refine ⟨(prop2_makespanOptimal_iff hb23 hb31 hb1z hzc hcx hxy ord3214).mpr (Or.inr rfl), ?_⟩
  intro i j hopt
  have hfeas := (prop2_makespanOptimal_iff hb23 hb31 hb1z hzc hcx hxy (ord3214.insertNeighbor i j)).mp hopt
  rcases hfeas with h2 | h4
  · -- Neighbor ends in job 2: by transition_barrier, F(3214) + (m - h) ≤ F(neighbor) (since ord3214's 3rd pos is 0 ≠ 1)
    -- Wait: transition_barrier gives F(3214)+(m-h) ≤ F(3214) ∨ F(3214)+(m-h) ≤ F(neighbor).
    -- Directly: since ord3214 2 = 0 ≠ 1, moving to end in 2 forces q 2 = 3, so F(neighbor) ≥ F(3142) = F(3214) + (m - h) ≥ F(3214)!
    have hmh0 : 0 ≤ (y - x) - (x - c) := sub_nonneg.mpr hmh
    have hstep : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 ≤
        totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) := by
      have := add_le_add_left hmh0 (totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214)
      rwa [add_zero] at this
    rcases theorem2_transition_barrier hb23 hb31 hb1z hzc hcx hxy hmh ord3214 rfl i j h2 with hself | hnbr
    · -- Only possible if m = h; handle directly: q 2 = 3!
      have hq2_3 : (ord3214.insertNeighbor i j) 2 = 3 := by
        have hcheck : ∀ a b : Fin 4, (ord3214.insertNeighbor a b) 3 = 1 → (ord3214.insertNeighbor a b) 2 = 3 := by
          decide
        exact hcheck i j h2
      have h3142_eq : totalFlow (prop2Inst b2 b3 b1 z c x y) ord3214 + ((y - x) - (x - c)) =
          totalFlow (prop2Inst b2 b3 b1 z c x y) ord3142 := by
        rw [← theorem2_exit_offset hb23 hb31 hb1z hzc hcx hxy, add_comm, sub_add_cancel]
      apply le_trans hstep
      rw [h3142_eq]
      let q := ord3214.insertNeighbor i j
      have hq01 : (q 0 = 2 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 2) := by
        have hcheck : ∀ a b : Fin 4, (ord3214.insertNeighbor a b) 3 = 1 →
            ((ord3214.insertNeighbor a b) 0 = 2 ∧ (ord3214.insertNeighbor a b) 1 = 0) ∨
            ((ord3214.insertNeighbor a b) 0 = 0 ∧ (ord3214.insertNeighbor a b) 1 = 2) := by
          decide
        exact hcheck i j h2
      rcases hq01 with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
      · rw [fmd_totalFlow_4 _ hFMD ord3142, fmd_totalFlow_4 _ hFMD q, hq0, hq1, hq2_3, h2]
        exact le_refl _
      · rw [fmd_totalFlow_4 _ hFMD ord3142, fmd_totalFlow_4 _ hFMD q, hq0, hq1, hq2_3, h2]
        change natCast 4 * z + natCast 3 * y + natCast 2 * c + x + sumFin (prop2Inst b2 b3 b1 z c x y).b ≤
               natCast 4 * y + natCast 3 * z + natCast 2 * c + x + sumFin (prop2Inst b2 b3 b1 z c x y).b
        apply add_le_add_right; apply add_le_add_right; apply add_le_add_right
        have hzy : z ≤ y := le_trans (le_of_lt hzc) (le_trans (le_of_lt hcx) (le_of_lt hxy))
        rw [natCast_4, natCast_3]; simp only [right_distrib, one_mul]
        have h1 : (z + z + z + z) + (y + y + y) = (z + z + z + (y + y + y)) + z := by
          rw [add_assoc (z + z + z) z (y + y + y), add_comm z (y + y + y), ← add_assoc]
        have h2' : (y + y + y + y) + (z + z + z) = (z + z + z + (y + y + y)) + y := by
          rw [add_assoc (y + y + y) y (z + z + z), add_comm y (z + z + z),
              ← add_assoc (y + y + y) (z + z + z) y, add_comm (y + y + y) (z + z + z)]
        rw [h1, h2']; exact add_le_add_left hzy _
    · exact le_trans hstep hnbr
  · -- Neighbor ends in job 4: since ord3214 has sorted prefix (z < x < y), it minimizes over all orders ending in 4!
    let q := ord3214.insertNeighbor i j
    rw [fmd_totalFlow_4 _ hFMD ord3214, fmd_totalFlow_4 _ hFMD q]
    apply add_le_add_right
    have hzx : z ≤ x := le_trans (le_of_lt hzc) (le_of_lt hcx)
    have hxy' : x ≤ y := le_of_lt hxy
    have hzy : z ≤ y := le_trans hzx hxy'
    -- Enumerate the 3! = 6 permutations of {0, 1, 2} for (q 0, q 1, q 2)
    -- Using rearrangement_sorted_le on the 3-element prefix!
    let ρ : Perm 4 := q.symm.comp ord3214
    have hρ3 : ρ 3 = 3 := by
      change q.invFun (ord3214 3) = 3
      have h3 : ord3214 3 = 3 := rfl
      exact (congrArg q.invFun (h3.trans h4.symm)).trans (q.left_inv 3)
    have hρlt : ∀ k : Fin 3, (ρ k.castSucc).val < 3 := by
      intro k
      have hne : ρ k.castSucc ≠ 3 := fun heq => by
        have h1 := ρ.injective (heq.trans hρ3.symm)
        have h2 := congrArg Fin.val h1; simp at h2; omega
      have := (ρ k.castSucc).isLt
      have : (ρ k.castSucc).val ≠ 3 := fun h => hne (Fin.ext h)
      omega
    have hρinvlt : ∀ k : Fin 3, (ρ.invFun k.castSucc).val < 3 := by
      intro k
      have hne : ρ.invFun k.castSucc ≠ 3 := fun heq => by
        have h1 := congrArg ρ heq; rw [ρ.right_inv, hρ3] at h1
        have h2 := congrArg Fin.val h1; simp at h2; omega
      have := (ρ.invFun k.castSucc).isLt
      have : (ρ.invFun k.castSucc).val ≠ 3 := fun h => hne (Fin.ext h)
      omega
    let τ : Perm 3 := {
      toFun := fun k => ⟨(ρ k.castSucc).val, hρlt k⟩
      invFun := fun k => ⟨(ρ.invFun k.castSucc).val, hρinvlt k⟩
      left_inv := fun k => by apply Fin.ext; dsimp; rw [ρ.left_inv]; rfl
      right_inv := fun k => by apply Fin.ext; dsimp; rw [ρ.right_inv]; rfl
    }
    have hτeq : ∀ k : Fin 3, (prop2Inst b2 b3 b1 z c x y).a (q (τ k).castSucc) =
        (prop2Inst b2 b3 b1 z c x y).a (ord3214 k.castSucc) := by
      intro k
      have hc : (τ k).castSucc = ρ k.castSucc := Fin.ext rfl
      rw [hc]; change (prop2Inst b2 b3 b1 z c x y).a (q (q.invFun (ord3214 k.castSucc))) = _
      rw [q.right_inv]
    have hsort3 : ∀ a b : Fin 3, a.val ≤ b.val →
        (prop2Inst b2 b3 b1 z c x y).a (q (τ a).castSucc) ≤
        (prop2Inst b2 b3 b1 z c x y).a (q (τ b).castSucc) := by
      intro a b hab
      rw [hτeq a, hτeq b]
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact le_refl _
      | ⟨0, _⟩, ⟨1, _⟩ => exact hzx
      | ⟨0, _⟩, ⟨2, _⟩ => exact hzy
      | ⟨1, _⟩, ⟨1, _⟩ => exact le_refl _
      | ⟨1, _⟩, ⟨2, _⟩ => exact hxy'
      | ⟨2, _⟩, ⟨2, _⟩ => exact le_refl _
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp at hab; omega
      | ⟨2, _⟩, ⟨0, _⟩ => dsimp at hab; omega
      | ⟨2, _⟩, ⟨1, _⟩ => dsimp at hab; omega
      | ⟨_ + 3, hk⟩, _ => omega
      | _, ⟨_ + 3, hk⟩ => omega
    have hrearr := rearrangement_sorted_le (fun k : Fin 3 => (prop2Inst b2 b3 b1 z c x y).a (q k.castSucc)) τ hsort3
    have hsum3 : sumFin (fun k : Fin 3 => (prop2Inst b2 b3 b1 z c x y).a (ord3214 k.castSucc)) =
        sumFin (fun k : Fin 3 => (prop2Inst b2 b3 b1 z c x y).a (q k.castSucc)) := by
      have h1 := sumFin_perm (fun k : Fin 3 => (prop2Inst b2 b3 b1 z c x y).a (q k.castSucc)) τ
      rw [← h1]; apply sumFin_congr; intro k; exact (hτeq k).symm
    -- Expand 4 a_0 + 3 a_1 + 2 a_2 + a_3 = (3 a_0 + 2 a_1 + a_2) + (a_0 + a_1 + a_2) + a_3
    have hdecomp4 : ∀ (u0 u1 u2 u3 : R),
        natCast 4 * u0 + natCast 3 * u1 + natCast 2 * u2 + u3 =
        (natCast 3 * u0 + natCast 2 * u1 + u2) + (u0 + u1 + u2) + u3 := by
      intro u0 u1 u2 u3
      congr 1
      have h4 : natCast 4 * u0 = natCast 3 * u0 + u0 := by rw [natCast_succ, right_distrib, one_mul]
      have h3 : natCast 3 * u1 = natCast 2 * u1 + u1 := by rw [natCast_succ, right_distrib, one_mul]
      have h2 : natCast 2 * u2 = u2 + u2 := by rw [natCast_2, right_distrib, one_mul]
      rw [h4, h3, h2]
      have htri : ∀ a1 b1 a2 b2 a3 b3 : R,
          (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) := by
        intro a1 b1 a2 b2 a3 b3
        rw [add_assoc a1 b1 (a2 + b2), ← add_assoc b1 a2 b2, add_comm b1 a2, add_assoc a2 b1 b2,
            ← add_assoc a1 a2 (b1 + b2),
            add_assoc (a1 + a2) (b1 + b2) (a3 + b3),
            ← add_assoc (b1 + b2) a3 b3, add_comm (b1 + b2) a3, add_assoc a3 (b1 + b2) b3,
            ← add_assoc (a1 + a2) a3 (b1 + b2 + b3)]
      exact htri (natCast 3 * u0) u0 (natCast 2 * u1) u1 u2 u2
    rw [hdecomp4, hdecomp4, h4]
    have h3ord : ord3214 3 = 3 := rfl
    rw [h3ord]
    apply add_le_add_right
    have hs1 : sumFin (fun k : Fin 3 => natCast (3 - k.val) * (prop2Inst b2 b3 b1 z c x y).a (q (τ k).castSucc)) =
        natCast 3 * (prop2Inst b2 b3 b1 z c x y).a (ord3214 0) +
        natCast 2 * (prop2Inst b2 b3 b1 z c x y).a (ord3214 1) +
        (prop2Inst b2 b3 b1 z c x y).a (ord3214 2) := by
      simp only [sumFin_succ, sumFin_zero, zero_add]
      change natCast 3 * (prop2Inst b2 b3 b1 z c x y).a (q (τ 0).castSucc) +
          natCast 2 * (prop2Inst b2 b3 b1 z c x y).a (q (τ 1).castSucc) +
          natCast 1 * (prop2Inst b2 b3 b1 z c x y).a (q (τ 2).castSucc) = _
      rw [hτeq 0, hτeq 1, hτeq 2]
      change natCast 3 * (prop2Inst b2 b3 b1 z c x y).a (ord3214 0) +
          natCast 2 * (prop2Inst b2 b3 b1 z c x y).a (ord3214 1) +
          natCast 1 * (prop2Inst b2 b3 b1 z c x y).a (ord3214 2) = _
      have h1 : (natCast 1 : R) * (prop2Inst b2 b3 b1 z c x y).a (ord3214 2) =
          (prop2Inst b2 b3 b1 z c x y).a (ord3214 2) := by
        rw [natCast_succ, natCast_zero, zero_add, one_mul]
      rw [h1]
    have hs2 : sumFin (fun k : Fin 3 => natCast (3 - k.val) * (prop2Inst b2 b3 b1 z c x y).a (q k.castSucc)) =
        natCast 3 * (prop2Inst b2 b3 b1 z c x y).a (q 0) +
        natCast 2 * (prop2Inst b2 b3 b1 z c x y).a (q 1) +
        (prop2Inst b2 b3 b1 z c x y).a (q 2) := by
      simp only [sumFin_succ, sumFin_zero, zero_add]
      change natCast 3 * (prop2Inst b2 b3 b1 z c x y).a (q 0) +
          natCast 2 * (prop2Inst b2 b3 b1 z c x y).a (q 1) +
          natCast 1 * (prop2Inst b2 b3 b1 z c x y).a (q 2) = _
      have h1 : (natCast 1 : R) * (prop2Inst b2 b3 b1 z c x y).a (q 2) =
          (prop2Inst b2 b3 b1 z c x y).a (q 2) := by
        rw [natCast_succ, natCast_zero, zero_add, one_mul]
      rw [h1]
    rw [hs1, hs2] at hrearr
    simp only [sumFin_succ, sumFin_zero, zero_add] at hsum3
    change ((prop2Inst b2 b3 b1 z c x y).a (ord3214 0) + (prop2Inst b2 b3 b1 z c x y).a (ord3214 1) +
            (prop2Inst b2 b3 b1 z c x y).a (ord3214 2)) =
           ((prop2Inst b2 b3 b1 z c x y).a (q 0) + (prop2Inst b2 b3 b1 z c x y).a (q 1) +
            (prop2Inst b2 b3 b1 z c x y).a (q 2)) at hsum3
    rw [hsum3]
    exact add_le_add_right hrearr _

end Prop2

end FlowshopBounds
