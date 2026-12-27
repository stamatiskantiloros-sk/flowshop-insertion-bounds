/-
  FlowshopBounds/CapWitness.lean
  Theorem 3: Kernel-checked exact integer verification that greedy best-improvement
  makespan-preserving insertion from Johnson's order in strict FMD can exceed n moves:
  - Witness 1 (n = 8): takes 9 accepted moves; 8-move cap halts at F = 1824 > 1823 = F*
  - Witness 2 (n = 15, |E| = 1): takes 16 accepted moves; 15-move cap halts at F = 1528981 > 1528967 = F*
  Also includes kernel-checked verification of the 6-job RMD Johnson witness (1355/939 > 7/5, Theorem 4B).
-/

namespace FlowshopBounds.CapWitness

/-- Exact integer two-machine permutation flow shop score `(M, F)` for a 0-indexed job list. -/
def scoreInt (a b : Array Int) (ord : List Nat) : Int × Int :=
  let rec go (xs : List Nat) (m1 m2 flow : Int) : Int × Int :=
    match xs with
    | [] => (m2, flow)
    | j :: rest =>
      let m1' := m1 + a.getD j 0
      let m2' := max m1' m2 + b.getD j 0
      go rest m1' m2' (flow + m2')
  go ord 0 0 0

/-- Insert element at 0-based index `i` into 0-based index `j` of a list. -/
def insertAt (ord : List Nat) (i j : Nat) : List Nat :=
  let job := ord.getD i 0
  let rem := ord.eraseIdx i
  rem.take j ++ [job] ++ rem.drop j

/-- Deterministic `(leftmost source i, leftmost destination j)` single-insertion neighbors,
    omitting `j = i` and redundant `j = i - 1`. -/
def insertionNeighbors (ord : List Nat) : List (List Nat) :=
  let n := ord.length
  (List.range n).flatMap fun i =>
    (List.range n).filterMap fun j =>
      if j == i || (i > 0 && j + 1 == i) then none
      else some (insertAt ord i j)

/-- One best-improvement makespan-preserving insertion step. -/
def bestInsertStep (a b : Array Int) (ord : List Nat) (M F : Int) : Option (List Nat × Int) :=
  let nbrs := insertionNeighbors ord
  let rec go (xs : List (List Nat)) (best : Option (List Nat × Int)) (bestF : Int) :
      Option (List Nat × Int) :=
    match xs with
    | [] => best
    | q :: rest =>
      let (mq, fq) := scoreInt a b q
      if mq == M && fq < bestF then
        go rest (some (q, fq)) fq
      else
        go rest best bestF
  go nbrs none F

/-- Run best-improvement makespan-preserving insertion for at most `fuel` moves,
    returning `(finalOrder, acceptedMoves, finalMakespan, finalFlow)`. -/
def descent (a b : Array Int) (start : List Nat) (fuel : Nat) : List Nat × Nat × Int × Int :=
  let (M0, F0) := scoreInt a b start
  let rec go (rem : Nat) (cur : List Nat) (steps : Nat) (curF : Int) : List Nat × Nat × Int × Int :=
    match rem with
    | 0 => (cur, steps, M0, curF)
    | k + 1 =>
      match bestInsertStep a b cur M0 curF with
      | none => (cur, steps, M0, curF)
      | some (nxt, nxtF) => go k nxt (steps + 1) nxtF
  go fuel start 0 F0

/-- Strict FMD check: `min a > max b`. -/
def isStrictFMDInt (a b : Array Int) : Bool :=
  a.toList.all fun aj => b.toList.all fun bk => bk < aj

/-- Strict RMD check: `min b ≥ max a`. -/
def isRMDInt (a b : Array Int) : Bool :=
  a.toList.all fun aj => b.toList.all fun bk => aj ≤ bk

/-! ### Theorem 3, Witness 1: n = 8 FMD instance taking 9 accepted moves -/

def w8_a : Array Int := #[210, 211, 173, 29, 17, 16, 20, 18]
def w8_b : Array Int := #[3, 7, 1, 6, 1, 1, 1, 7]
-- Johnson order (all a > b, descending b, tie by increasing label): 2,8,4,1,3,5,6,7 (0-based: 1,7,3,0,2,4,5,6)
def w8_johnson : List Nat := [1, 7, 3, 0, 2, 4, 5, 6]

theorem witness8_strict_fmd : isStrictFMDInt w8_a w8_b = true := by decide

theorem witness8_uncapped_9_moves :
    descent w8_a w8_b w8_johnson 20 = ([5, 4, 7, 6, 3, 0, 1, 2], 9, 695, 1823) := by decide

theorem witness8_capped_8_suboptimal :
    descent w8_a w8_b w8_johnson 8 = ([5, 4, 7, 6, 3, 1, 0, 2], 8, 695, 1824) := by decide

theorem witness8_cap_not_local_min :
    (bestInsertStep w8_a w8_b [5, 4, 7, 6, 3, 1, 0, 2] 695 1824).isSome = true := by decide

/-! ### Theorem 3, Witness 2: n = 15 FMD instance with |E| = 1 taking 16 accepted moves -/

def w15_a : Array Int :=
  #[27614, 97504, 7921, 9190, 19771, 1376, 766, 3777, 694, 2741, 824, 326626, 19785, 1600, 17]
def w15_b : Array Int :=
  #[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
-- Johnson order (all a > b, strictly descending b): 0,1,...,14
def w15_johnson : List Nat := List.range 15

theorem witness15_strict_fmd : isStrictFMDInt w15_a w15_b = true := by decide

theorem witness15_unique_eligible :
    (w15_b.toList.filter (· == 1)).length = 1 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem witness15_uncapped_16_moves :
    (descent w15_a w15_b w15_johnson 30).2 = (16, 520207, 1528967) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem witness15_capped_15_suboptimal :
    (descent w15_a w15_b w15_johnson 15).2 = (15, 520207, 1528981) := rfl

/-! ### Theorem 4B, Compact 6-job RMD Johnson Refutation of 7/5 (1355/939 > 7/5) -/

def rmd6_a : Array Int := #[1, 1, 2, 2, 3, 4]
def rmd6_b : Array Int := #[144, 40, 5, 6, 347, 4]
-- Johnson order (all a ≤ b, nondecreasing a, tie by increasing label): 0,1,2,3,4,5
def rmd6_johnson : List Nat := [0, 1, 2, 3, 4, 5]
-- Optimal order: job 2 first (a=1, b=40), then remaining sorted by b: [1, 5, 2, 3, 0, 4]
def rmd6_opt : List Nat := [1, 5, 2, 3, 0, 4]

theorem rmd6_is_rmd : isRMDInt rmd6_a rmd6_b = true := by decide

theorem rmd6_johnson_2_moves_trap :
    descent rmd6_a rmd6_b rmd6_johnson 20 = ([0, 5, 2, 3, 1, 4], 2, 547, 1355) := by decide

theorem rmd6_opt_score :
    scoreInt rmd6_a rmd6_b rmd6_opt = (547, 939) := by decide

/-- Refutation of 7/5 in RMD (both uncapped and n-capped Johnson descent): 5 * 1355 > 7 * 939. -/
theorem rmd6_refutes_seven_fifths : (7 : Int) * 939 < 5 * 1355 := by decide

end FlowshopBounds.CapWitness
