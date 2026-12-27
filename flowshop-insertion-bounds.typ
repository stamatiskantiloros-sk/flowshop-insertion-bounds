// Tight Worst-Case Bounds for Makespan-Preserving Insertion Search
// in Two-Machine Permutation Flow Shops
// Self-contained peer-reviewable manuscript (Typst 0.15+)

#let ink = rgb("#1a202c")
#let muted = rgb("#4a5568")
#let border = rgb("#cbd5e0")
#let tint = rgb("#f8fafc")
#let accent = rgb("#1d4ed8")
#let teal = rgb("#0f766e")
#let red = rgb("#b91c1c")
#let amber = rgb("#92400e")

#set document(
  title: "Tight Worst-Case Bounds for Makespan-Preserving Insertion Search in Two-Machine Flow Shops",
  date: datetime(year: 2026, month: 12, day: 25),
)

#set page(
  paper: "us-letter",
  margin: (top: 0.82in, bottom: 0.80in, left: 0.85in, right: 0.85in),
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: "Helvetica Neue", size: 7.9pt, fill: muted)
      grid(
        columns: (1fr, auto),
        align: (left, right),
        [Tight Worst-Case Bounds for Insertion Search in Two-Machine Flow Shops],
        [Analytical Study & Exact Verification],
      )
      v(-2pt)
      line(length: 100%, stroke: 0.4pt + border)
    }
  },
  footer: context {
    set text(font: "Helvetica Neue", size: 8.1pt, fill: muted)
    align(center)[#counter(page).display("1 / 1", both: true)]
  },
)

#set text(
  font: "STIX Two Text",
  size: 9.8pt,
  fill: ink,
  lang: "en",
)

#show math.equation: set text(font: "STIX Two Math", size: 9.8pt)
#show raw: set text(font: "Menlo", size: 8.2pt)

#set par(
  justify: true,
  leading: 0.58em,
  spacing: 0.60em,
)

#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  v(0.95em, weak: true)
  block(breakable: false)[
    #set text(font: "Helvetica Neue", size: 11.6pt, weight: "bold", fill: ink)
    #counter(heading).display() #h(0.45em) #it.body
    #v(-3pt)
    #line(length: 100%, stroke: 0.6pt + border)
  ]
  v(0.30em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.75em, weak: true)
  block(breakable: false)[
    #set text(font: "Helvetica Neue", size: 10pt, weight: "bold", fill: rgb("#1e293b"))
    #counter(heading).display() #h(0.4em) #it.body
  ]
  v(0.20em, weak: true)
}

#set table(
  stroke: (x, y) => (
    top: if y == 0 { 1pt + ink } else if y == 1 { 0.6pt + ink } else { 0.35pt + border },
    bottom: 0.35pt + border,
    left: none,
    right: none,
  ),
  inset: (x: 5.5pt, y: 4pt),
)
#show table: set par(justify: false, leading: 0.48em)
#show table: set text(size: 8.9pt)
#show table.cell.where(y: 0): set text(font: "Helvetica Neue", size: 8.2pt, weight: "bold", fill: ink)
#show figure.caption: set text(size: 8.9pt, fill: muted)

// Clean formal environments
#let envbox(kind, label, title: none, color: accent, breakable: true, body) = {
  v(0.40em, weak: true)
  block(
    width: 100%,
    inset: (left: 10pt, right: 9pt, top: 6.5pt, bottom: 6.5pt),
    fill: tint,
    stroke: (left: 2.2pt + color, top: 0.35pt + border, right: 0.35pt + border, bottom: 0.35pt + border),
    radius: (right: 3pt),
    breakable: breakable,
  )[
    #text(font: "Helvetica Neue", size: 9.2pt, weight: "bold", fill: color)[#kind #label]
    #if title != none [ #text(font: "Helvetica Neue", size: 9.2pt, weight: "bold", fill: ink)[(#title).] ] else [.]
    #h(0.35em)
    #body
  ]
  v(0.38em, weak: true)
}

#let proof(title: "Proof", body) = {
  v(0.18em, weak: true)
  block(width: 100%, breakable: true)[
    #emph[#title.] #h(0.25em) #body #h(1fr) $square$
  ]
  v(0.45em, weak: true)
}

#let remark(title: "Remark", body) = {
  v(0.28em, weak: true)
  block(
    width: 100%,
    inset: (left: 9pt, right: 8pt, top: 5.5pt, bottom: 5.5pt),
    fill: rgb("#fffbeb"),
    stroke: (left: 1.8pt + amber),
    breakable: true,
  )[
    #text(font: "Helvetica Neue", size: 8.8pt, weight: "bold", fill: amber)[#title.] #h(0.25em)
    #set text(size: 9.2pt)
    #body
  ]
  v(0.30em, weak: true)
}

#let ord(s) = raw(s)

// ============================================================================
// TITLE BLOCK & ABSTRACT
// ============================================================================

#align(left)[
  #text(font: "Helvetica Neue", size: 8.3pt, weight: "bold", tracking: 0.08em, fill: accent)[
    ANALYTICAL RESEARCH NOTE · TWO-MACHINE LEXICOGRAPHIC PERMUTATION FLOW SHOP
  ]
  #v(3pt)
  #text(font: "Helvetica Neue", size: 17pt, weight: "bold", fill: ink, tracking: -0.01em)[
    Tight Worst-Case Bounds for Makespan-Preserving Insertion Search in Two-Machine Flow Shops
  ]
  #v(4pt)
  #text(size: 10pt, fill: muted)[
    Exact Layer-Cake Identities, Parametric Barrier Generalization, Move-Cap Separation, Reverse-Dominance Refutation, and Universal Three-Job Exactness
  ]
  #v(7pt)
  #line(length: 100%, stroke: 1.1pt + ink)
]

#v(3pt)

#block(
  width: 100%,
  inset: (x: 10pt, y: 8pt),
  fill: tint,
  stroke: 0.5pt + border,
  radius: 3pt,
)[
  #text(font: "Helvetica Neue", size: 8.6pt, weight: "bold", tracking: 0.05em, fill: ink)[ABSTRACT]
  #v(2.5pt)
  #set text(size: 9.2pt)
  We establish tight worst-case performance bounds for makespan-preserving single-insertion local search on the bicriteria two-machine permutation flow-shop problem $F 2 bar.v bar.v "Lex"(C_max, sum C_j)$: minimize makespan $M$ first, then total machine-2 completion time $F$. To keep every guarantee transparent and referee-verifiable, we strictly separate three objects: (i) _any_ makespan-preserving insertion-local minimum, (ii) _uncapped_ greedy best-improvement insertion from Johnson's order to convergence, and (iii) the _$n$-move-capped_ implementation.

  In the *first-machine-dominant class* ($min_j a_j >= max_j b_j$), an exact five-term layer-cake identity proves that every insertion-local minimum satisfies the strict, dimension-free bound $(F - F^*) slash F < 2 slash 7$ (equivalently $F slash F^* < 7 slash 5$ and $(F - F^*) slash F^* < 2 slash 5$), with explicit positive slack $7 F^* - 5 F >= 2 sum_j b_j + n(n+1) min_j a_j > 0$. Equality is never attained, even on nonnegative durations with $F^* > 0$. The supremum $2 slash 7$ ($7 slash 5$) is sharp: it is approached by strict local minima for every $n >= 3$, and by one-move Johnson best-insertion descent for every $n >= 4$. We generalize the four-job counterexample family (Proposition 2 of the companion computational draft) to a four-parameter family $z < c < x < y$ with $h = x - c$ and $m = y - x >= h$, proving closed-form neighbor costs, exact gap $2 h$, and exact insertion-only minimax escape rise (equal to Hajek depth) $m - h$ across all feasible paths—decoupling gap and barrier independently across $(0, infinity)$. We further prove by explicit integer witnesses ($n = 8$ in $9$ moves, and $n = 15$ with a unique eligible endpoint in $16$ moves) that greedy best-insertion in first-machine dominance can exceed $n$ accepted moves, so local-optimum bounds do not transfer silently to #box[$n$-capped] trajectories.

  In the *second-machine-dominant class* ($min_j b_j >= max_j a_j$), the $7 slash 5$ bound fails sharply. A dual layer-cake identity establishes the tight strict local-optimum bound $F slash F^* < (n^2 - n + 1) slash (2 n - 1) ~ n slash 2$ for all $n >= 2$. Even from Johnson's order, an explicit two-move family approaches $F slash F^* -> (2 n - 3) slash n -> 2$ for every $n >= 6$ (with a six-job integer witness attaining $1355 slash 939 approx 1.4430 > 7 slash 5$), whereas when exactly two jobs tie for minimum first-machine time we prove $F slash F^* < 3$. Finally, while unrestricted two-machine instances inherit all reverse-dominance refutations for $n >= 4$, we prove that for *every* unrestricted instance with $n <= 3$, best-improvement insertion from *any* valid Johnson order attains $(M^*, F^*)$ in at most two moves. Every theorem, identity, edge case, and witness is verified in exact integer and rational arithmetic by `verify_bounds.py`.

  #v(2pt)
  #text(font: "Helvetica Neue", size: 8.1pt, fill: muted)[
    *Keywords:* two-machine permutation flow shop · lexicographic optimization · insertion local search · locality gap · layer-cake identity · minimax escape rise · Johnson's rule
  ]
]

// ============================================================================
// SECTION 1: PROBLEM MODEL, NOTATION, AND THE THREE OBJECTS
// ============================================================================

= Problem Statement, Notation, and Search Objects

We study $n >= 1$ jobs indexed by $1, dots, n$, all available at time $0$, with positive real processing times $a_j > 0$ on machine 1 and $b_j > 0$ on machine 2. Both machines process the jobs in the same permutation $pi = (pi_1, dots, pi_n)$, with unlimited intermediate buffer, zero transfer/setup times, and no preemption. Starting every operation as early as possible defines the completion epochs $A_k (pi)$ on machine 1 and $C_k (pi)$ on machine 2 by $A_0 = C_0 = 0$ and
$ A_k (pi) = A_(k-1) (pi) + a_(pi_k), quad C_k (pi) = max(A_k (pi), C_(k-1) (pi)) + b_(pi_k) quad (1 <= k <= n). $
The two objectives are *makespan* $M(pi) := C_n (pi)$ and *total machine-2 completion time* (total flow time) $F(pi) := sum_(k=1)^n C_k (pi)$. Writing $B_k (pi) := sum_(h=1)^k b_(pi_h)$ (with $B_0 = 0$) and defining the cumulative machine-2 idle time through position $k$ as $I_k (pi) := C_k (pi) - B_k (pi)$, the recurrence $I_k = max(I_(k-1), A_k - B_(k-1))$ iterates to
$ I_k (pi) = max_(1 <= h <= k) (A_h (pi) - B_(h-1) (pi)), quad M(pi) = B_n + I_n (pi), quad F(pi) = sum_(k=1)^n (n - k + 1) b_(pi_k) + sum_(k=1)^n I_k (pi). $
We minimize $(M(pi), F(pi))$ *lexicographically*: let $M^* := min_pi M(pi)$, call a permutation $pi$ *feasible* if $M(pi) = M^*$, and let $F^* := min_(pi : M(pi) = M^*) F(pi)$. Denote the set of exact lexicographic optima by $Omega^* := {pi : M(pi) = M^* "and" F(pi) = F^*}$.

#figure(
  table(
    columns: (1.42fr, 1.38fr, 1.44fr, 1.24fr),
    align: (left, left, left, left),
    [Regime & Size], [Any Insertion-Local Min], [Uncapped Johnson Descent], [$n$-Capped Johnson Descent],
    [*First-machine dominant*\ ($min a >= max b$), $n <= 2$],
    [Exact ($F slash F^* = 1$)],
    [Exact ($<= 1$ move)],
    [Exact ($<= 1$ move)],
    [*First-machine dominant*,\ $n = 3$],
    [Strict $F slash F^* < 7 slash 5$\ (tight sup $7 slash 5$; Thm. 1)],
    [*Exact* ($F slash F^* = 1$,\ $<= 2$ moves; Thm. 5)],
    [*Exact* ($<= 2$ moves)],
    [*First-machine dominant*,\ $n >= 4$],
    [*Strict $F slash F^* < 7 slash 5$*\ (tight sup $7 slash 5$; Thm. 1)],
    [*Strict $F slash F^* < 7 slash 5$*\ (sup $7 slash 5$ in $1$ move; Thm. 1)],
    [*Can stop before local min*\ ($n=8$: 9 moves; $n=15$, $|E|=1$: 16 moves; Thm. 3)],
    [*Second-machine dominant*\ ($min b >= max a$), $n >= 2$],
    [*Strict $F slash F^* < (n^2 - n + 1) slash (2 n - 1)$*\ (tight, $~ n slash 2$; *$7 slash 5$ fails $n >= 4$*; Thm. 4A)],
    [*$7 slash 5$ fails $n >= 6$*: 2-move family $-> (2 n - 3) slash n -> 2$ (Thm. 4B); if $|E_1| = 2$, $F slash F^* < 3$ (Thm. 4C)],
    [*$7 slash 5$ fails $n >= 6$*\ ($1355 slash 939 approx 1.443$ in $2$ moves; Thm. 4B)],
    [*Unrestricted* ($a_j, b_j > 0$),\ $n <= 3$],
    [Can approach $7 slash 5$ at $n = 3$ (via dominant cases)],
    [*Exact for all $n <= 3$*\ (any Johnson tie-break, $<= 2$ moves; Thm. 5)],
    [*Exact for all $n <= 3$*\ ($<= 2$ moves)],
    [*Unrestricted*, $n >= 4$],
    [Unbounded: $sup >= (n^2 - n + 1) slash (2 n - 1) ~ n slash 2$],
    [*$7 slash 5$ fails $n >= 6$* ($sup >= 2$); pair exchange also fails at $n = 6$],
    [*$7 slash 5$ fails $n >= 6$*],
  ),
  caption: [Complete summary of worst-case guarantees across machine-dominance regimes and the three search objects.],
)

== Initialization, Insertion Neighborhood, and Escape Metrics

#envbox("Definition", "1", title: [Johnson initialization and makespan-preserving insertion search])[
  1. *Johnson order.* Partition ${1, dots, n}$ into $U := {j : a_j <= b_j}$ and $V := {j : a_j > b_j}$. Order $U$ by nondecreasing $a_j$, followed by $V$ by nonincreasing $b_j$. Unless stated otherwise, break equal-key ties by increasing job label $j$. By Johnson's theorem (1954), every such order attains $M^*$.
  2. *Single-insertion neighborhood.* From $pi = (pi_1, dots, pi_n)$, removing $pi_i$ from position $i$ and reinserting it at position $j != i$ gives a neighbor $pi'$. Because moving $pi_i$ one slot left ($j = i - 1$) produces the same permutation as moving $pi_(i-1)$ one slot right, omitting $j = i - 1$ enumerates all $(n - 1)^2$ distinct neighbors $cal(N)_"ins" (pi)$ in deterministic `(leftmost source i, leftmost destination j)` order. A neighbor $pi' in cal(N)_"ins" (pi)$ is *feasible* if $M(pi') = M^*$.
  3. *Three strictly distinct search objects.*
     - *Any insertion-local minimum:* a feasible order $pi$ with $F(pi') >= F(pi)$ for all feasible $pi' in cal(N)_"ins" (pi)$ (*strict* if $F(pi') > F(pi)$ for every feasible $pi' in cal(N)_"ins" (pi)$).
     - *Uncapped Johnson best-insertion descent:* starting from Johnson's order $pi^((0))$, repeatedly move from $pi^((t))$ to the feasible $pi' in cal(N)_"ins" (pi^((t)))$ minimizing $F(pi')$ subject to $F(pi') < F(pi^((t)))$ (tie-breaking by earliest `(i, j)` in $cal(N)_"ins"$), stopping only when no strictly improving feasible insertion exists. Since $F$ decreases strictly over a finite set, this always terminates at an insertion-local minimum.
     - *$n$-capped Johnson best-insertion descent:* the same deterministic trajectory stopped as soon as either no strictly improving feasible insertion exists *or* $n$ moves have been accepted (an $O(n^4)$ move-capped budget).
  4. *Minimax escape rise and Hajek depth.* Let $G_"ins"$ be the undirected graph on all feasible permutations with edges joining insertion neighbors. For any feasible $p$, define the *insertion-only minimax escape rise* to $Omega^*$ by
     $ H_"ins" (p) := min_(gamma in cal(P)(p, Omega^*)) max_(q in gamma) (F(q) - F(p)), $
     where $cal(P)(p, Omega^*)$ is the set of all paths in $G_"ins"$ from $p$ to any optimal schedule in $Omega^*$. Replacing $Omega^*$ by ${q : M(q) = M^*, F(q) < F(p)}$ yields Hajek's depth (1988, §1, p. 313), so $"depth"(p) <= H_"ins" (p)$.
]

== Normalization Conventions and Notation Guide

Because different studies report either the savings fraction relative to the returned schedule or the approximation ratio relative to the optimum, note the exact algebraic equivalences for any $F >= F^* > 0$:
$ r := F / F^* quad <==> quad (F - F^*) / F = 1 - 1 / r quad <==> quad (F - F^*) / F^* = r - 1. $
In particular, the threshold $r = 7 slash 5 = 1.4$ is identical to savings fraction $(F - F^*) slash F = 2 slash 7 approx 0.285714$ and excess over optimum $(F - F^*) slash F^* = 2 slash 5 = 0.4$.

#figure(
  table(
    columns: (0.95fr, 2.75fr, 1.35fr),
    align: (left, left, left),
    [Symbol], [Meaning], [Regime / Domain],
    [$a_j, b_j > 0$], [Processing times of job $j$ on machine 1 and machine 2], [All sections ($1 <= j <= n$)],
    [$M(pi), F(pi)$], [Makespan $C_n (pi)$ and total machine-2 completion time $sum_(k=1)^n C_k (pi)$], [All sections],
    [$x_+$], [Positive part $max(x, 0)$], [All sections],
    [$E, A, B$], [Eligible last jobs $E = {j : b_j = min_i b_i}$; $A = max_(j in E) a_j$; $B = a_(pi_n)$], [FMD: $min_j a_j >= max_j b_j$],
    [$E_1, B^*, B_1$], [Eligible first jobs $E_1 = {j : a_j = min_i a_i}$; $B^* = min_(j in E_1) b_j$; $B_1 = b_(pi_1)$], [RMD: $min_j b_j >= max_j a_j$],
    [$r(u)$], [Tail count $hash{i in {1, dots, n} : a_i >= u}$ (FMD) or $hash{i : b_i >= u}$ (RMD)], [For $u > 0$, integer in $[0, n]$],
    [$Delta_"ins" (pi)$], [Exact cost change of moving an optimal eligible job to the endpoint slot], [$>= 0$ iff local min (Lemmas 1–2)],
  ),
  caption: [Summary of notation used throughout the analytical proofs.],
)

// ============================================================================
// SECTION 2: FIRST-MACHINE-DOMINANT CLASS (THEOREM 1)
// ============================================================================

= First-Machine-Dominant Class ($min_j a_j >= max_j b_j$)

In this section we assume $min_j a_j >= max_j b_j$ (first machine uniformly slower, or tied at the boundary). Every result holds for arbitrary positive real durations $a_j, b_j > 0$ and arbitrary $n >= 1$.

== Cost Structure, Endpoint Rule, and Boundary Feasibility

#envbox("Proposition", "1", title: [Cost decomposition and optimal endpoint rule (Gupta, Neppalli & Werner 2001, Thm. 10; T'Kindt et al. ORP3 2001, Thm. 2)], color: teal)[
  Assume $min_j a_j >= max_j b_j$ with all $a_j, b_j > 0$. Then for every permutation $pi$:
  1. $C_k (pi) = A_k (pi) + b_(pi_k)$ for all $1 <= k <= n$, and consequently
     $ M(pi) = sum_(j=1)^n a_j + b_(pi_n), quad F(pi) = sum_(k=1)^n (n - k + 1) a_(pi_k) + sum_(j=1)^n b_j. $
  2. Letting $b_min := min_j b_j$, $E := {j : b_j = b_min}$, and $A := max_(j in E) a_j$, a schedule $pi$ is feasible iff $pi_n in E$, and attains $F^*$ iff $pi_n in E$ has $a_(pi_n) = A$ and the prefix satisfies $a_(pi_1) <= a_(pi_2) <= dots <= a_(pi_(n-1))$.
  3. Johnson's order (Definition 1) is always feasible, including on the boundary $min_j a_j = max_j b_j$.
]

#proof[
  For Part 1, $C_1 (pi) = a_(pi_1) + b_(pi_1) = A_1 (pi) + b_(pi_1)$. Inductively, if $C_(k-1) (pi) = A_(k-1) (pi) + b_(pi_(k-1))$, then $a_(pi_k) >= min_j a_j >= max_j b_j >= b_(pi_(k-1))$ implies $A_k (pi) = A_(k-1) (pi) + a_(pi_k) >= C_(k-1) (pi)$, so $C_k (pi) = A_k (pi) + b_(pi_k)$. Summing $C_k (pi) = sum_(h=1)^k a_(pi_h) + b_(pi_k)$ over $k = 1, dots, n$ counts each $a_(pi_k)$ exactly $n - k + 1$ times and each $b_j$ once.

  For Part 2, $M(pi) = sum_j a_j + b_(pi_n)$ is minimized iff $pi_n in E$. For any fixed choice of $pi_n in E$, the rearrangement inequality minimizes $sum_(k=1)^(n-1) (n - k + 1) a_(pi_k)$ iff $a_(pi_1) <= dots <= a_(pi_(n-1))$. Choosing $pi_n in E$ with the largest possible $a_(pi_n) = A$ assigns the smallest weight $1$ to $A$ instead of a larger prefix weight: exchanging $pi_n$ with any $j^* in E$ having $a_(j^*) > a_(pi_n)$ at position $p < n$ changes $F$ by $(n - p)(a_(pi_n) - a_(j^*)) < 0$.

  For Part 3 (checking the boundary $min_j a_j = max_j b_j$ explicitly): if $b_min < max_j b_j$, then every $j in E$ satisfies $a_j >= min_i a_i >= max_i b_i > b_min = b_j$, so every $j in E$ lies in $V = {a > b}$ and has minimal $b$; hence $E$ forms the final block of Johnson's order and $pi_n in E$. If instead $b_min = max_j b_j$, then all $b_j$ are equal, so $E = {1, dots, n}$ and every permutation (including Johnson's) ends in $E$.
]

== Complete Characterization of Insertion-Local Minima

Before proving the $7 slash 5$ bound, we characterize _all_ makespan-preserving insertion-local minima in closed form, taking explicit care with repeated $a$-values, ties at $A$ or $B$, and endpoint degeneracies ($|E| = 1$, $|E| = n$, or $A = B$).

#envbox("Lemma", "1", title: [Exact characterization of FMD insertion-local minima])[
  Assume $min_j a_j >= max_j b_j$ and let $pi$ be feasible ($pi_n in E$) with $B := a_(pi_n) <= A := max_(j in E) a_j$. Define
  $ Delta_"ins" (pi) := sum_(i=1)^n (a_i - A)_+ - (A - B). $
  1. *(Weak local minimum)* $pi$ is a makespan-preserving insertion-local minimum if and only if
     $ a_(pi_1) <= a_(pi_2) <= dots <= a_(pi_(n-1)) quad "and" quad Delta_"ins" (pi) >= 0. $
     (When $A = B$, $pi$ is globally optimal and $Delta_"ins" (pi) = sum_(i=1)^n (a_i - A)_+ >= 0$ automatically.)
  2. *(Strict local minimum, $A > B$)* When $A > B$, $pi$ is a strict insertion-local minimum if and only if $a_(pi_1) < a_(pi_2) < dots < a_(pi_(n-1))$ and $Delta_"ins" (pi) > 0$.
  3. *(Strict local minimum, $A = B$)* When $A = B$, $pi$ is a strict insertion-local minimum if and only if $a_(pi_1) < a_(pi_2) < dots < a_(pi_(n-1))$ and it is not the case that both $pi_(n-1) in E$ and $a_(pi_(n-1)) = B$.
]

#proof[
  Every adjacent swap $(pi_k, pi_(k+1))$ inside the prefix ($1 <= k <= n - 2$) keeps $pi_n in E$ fixed (hence feasible) and changes $F$ by $a_(pi_(k+1)) - a_(pi_k)$. Thus $a_(pi_1) <= dots <= a_(pi_(n-1))$ is necessary for a local minimum (and strictly increasing for a strict local minimum). Conversely, when the prefix is sorted, it minimizes $sum_(k=1)^(n-1) (n - k + 1) a_(sigma_k)$ over all permutations $sigma$ of the prefix (uniquely when strictly sorted), so no prefix-only insertion decreases $F$.

  Now suppose the prefix is sorted and examine every insertion that changes the last job:

  *Move type (a): inserting a prefix job $pi_p$ ($1 <= p <= n - 1$) at position $n$.* This move is feasible iff $pi_p in E$. In the resulting schedule $pi'$, jobs $pi_(p+1), dots, pi_n$ each shift one slot left (each gaining $+1$ in weight), while $pi_p$ moves from weight $n - p + 1$ to weight $1$ (losing $n - p$ in weight). Therefore
  $ F(pi') - F(pi) = sum_(k=p+1)^n a_(pi_k) - (n - p) a_(pi_p) = sum_(k=p+1)^(n-1) (a_(pi_k) - a_(pi_p)) + (B - a_(pi_p)). $
  Because the prefix is sorted ($a_(pi_k) <= a_(pi_p)$ for $k <= p$ and $a_(pi_k) >= a_(pi_p)$ for $p < k <= n - 1$), we have the exact identity—regardless of ties at $a_(pi_p)$—
  $ sum_(k=p+1)^(n-1) (a_(pi_k) - a_(pi_p)) = sum_(k=1)^(n-1) (a_(pi_k) - a_(pi_p))_+. $
  - If $a_(pi_p) < B$, both terms in $sum_(k=1)^(n-1) (a_(pi_k) - a_(pi_p))_+ + (B - a_(pi_p))$ are nonnegative, with $B - a_(pi_p) > 0$, so $F(pi') > F(pi)$ strictly.
  - If $B <= a_(pi_p) <= A$, then $(a_(pi_n) - a_(pi_p))_+ = (B - a_(pi_p))_+ = 0$, so we may include $k = n$ in the sum:
    $ F(pi') - F(pi) = sum_(i=1)^n (a_i - a_(pi_p))_+ - (a_(pi_p) - B) =: phi(a_(pi_p)). $
    Observe that $phi(t) := sum_(i=1)^n (a_i - t)_+ - (t - B)$ is *strictly decreasing* in $t$: if $t_1 < t_2$, then $(a_i - t_2)_+ <= (a_i - t_1)_+$ for every $i$ while $-(t_2 - B) < -(t_1 - B)$. Whenever $A > B$, some eligible job $j^* in E$ with $a_(j^*) = A$ lies in the prefix, so $phi(a_(pi_p)) >= 0$ holds for every eligible prefix job iff $phi(A) = Delta_"ins" (pi) >= 0$ (and $phi(a_(pi_p)) > 0$ for all such jobs iff $Delta_"ins" (pi) > 0$).

  *Move type (b): moving the last job $pi_n$ to an earlier position $q <= n - 1$.* This makes $pi_(n-1)$ the new last job, so it is feasible iff $pi_(n-1) in E$.
  - If $A > B$ and $Delta_"ins" (pi) >= 0$, then $sum_(i=1)^n (a_i - A)_+ >= A - B > 0$, so $max_i a_i > A$. Because $a_(pi_n) = B < A$ and the prefix is sorted, $a_(pi_(n-1)) = max_i a_i > A = max_(j in E) a_j$, which forces $pi_(n-1) in.not E$. Thus every move of type (b) is infeasible.
  - If $A = B$, then $pi$ is globally optimal by Proposition 1, so $F(pi') >= F(pi)$ for all feasible $pi'$. For strictness under $A = B$ with $a_(pi_1) < dots < a_(pi_(n-1))$: if $pi_(n-1) in E$ and $a_(pi_(n-1)) = B$, swapping $pi_(n-1)$ and $pi_n$ is a neutral feasible insertion ($Delta F = 0$). If $a_(pi_(n-1)) < B$, every prefix job has $a < B$, so every type-(a) and feasible type-(b) move strictly raises $F$. If $a_(pi_(n-1)) > B$, then $pi_(n-1) in.not E$ (since $A = B$), so type-(b) moves are infeasible, and any eligible prefix job $pi_p$ has $p <= n - 2$ and $a_(pi_p) <= B < a_(pi_(n-1))$, so moving $pi_p$ to position $n$ crosses $pi_(n-1)$ and raises $F$ by at least $a_(pi_(n-1)) - B > 0$.
]

#remark(title: "Subtlety when A = B")[
  Part 3 of Lemma 1 illustrates a crisp distinction between insertion and swap neighborhoods: in the instance $(10, 5), (20, 1), (30, 5), (20, 1)$ ($E = {2, 4}$, $A = B = 20$), the optimal order #ord("1234") is a *strict* insertion-local minimum (every feasible insertion strictly increases $F$), even though swapping positions 2 and 4 yields a second global optimum #ord("1432") of identical cost.
]

== Exact Five-Term Layer-Cake Identity and Sharp $2 slash 7$ ($7 slash 5$) Theorem

We now prove the central worst-case theorem for the first-machine-dominant class.

#envbox("Theorem", "1", title: [Sharp $2 slash 7$ ($7 slash 5$) bound for first-machine dominance])[
  Let $n >= 1$ and let positive real durations $a_j, b_j > 0$ satisfy $min_j a_j >= max_j b_j$. For every makespan-preserving insertion-local minimum $pi$, let $B := a_(pi_n)$, $A := max_(j in E) a_j$, $Delta_"ins" := sum_(i=1)^n (a_i - A)_+ - (A - B) >= 0$, and $r(u) := hash{i in {1, dots, n} : a_i >= u}$ for $u > 0$. Then:
  1. *(Exact layer-cake identities)*
     $ F(pi) - F^* = integral_B^A r(u) dif u, $
     $ 7 F^* - 5 F(pi) &= 2 F(pi) - 7 (F(pi) - F^*) \
       &= 2 sum_(j=1)^n b_j + integral_0^B r(u)(r(u)+1) dif u + integral_B^A (r(u) - 2)^2 dif u + 4 Delta_"ins" + integral_A^infinity r(u)(r(u)-1) dif u. $
  2. *(Strict universal bound and explicit slack)* Every term on the right-hand side is nonnegative, and
     $ 7 F^* - 5 F(pi) >= 2 sum_(j=1)^n b_j + n(n+1) min_j a_j > 0. $
     Consequently, strictly for all positive durations (and even for nonnegative durations with $F^* > 0$ satisfying $min_j a_j >= max_j b_j$),
     $ (F(pi) - F^*) / F(pi) < 2/7 quad <==> quad F(pi) / F^* < 7/5 quad <==> quad (F(pi) - F^*) / F^* < 2/5. $
  3. *(Sharpness and reachability by job count $n$)*
     - For $n in {1, 2}$, every insertion-local minimum is globally optimal ($F(pi) = F^*$).
     - For $n = 3$, the supremum of $F(pi) slash F^*$ over strict insertion-local minima is $7 slash 5$, whereas Johnson best-insertion descent (uncapped or $n$-capped) always attains $F^*$ (Theorem 5).
     - For every $n >= 4$, the supremum of $F(pi) slash F^*$ is *exactly $7 slash 5$* (savings fraction $2 slash 7$) for all three objects—arbitrary strict local minima, uncapped Johnson best-insertion, and $n$-capped Johnson best-insertion—witnessed in $1$ move by positive integer instances.
]

#proof[
  *Part 1 (Layer-cake decomposition).* Using the elementary identity $a_i = integral_0^infinity bb(1)_(a_i >= u) dif u$ for every $a_i > 0$, Proposition 1 rewrites the total completion time of any permutation $sigma$ as
  $ F(sigma) = sum_(j=1)^n b_j + integral_0^infinity g_sigma (u) dif u, quad g_sigma (u) := sum_(k=1)^n (n - k + 1) bb(1)_(a_(sigma_k) >= u). $
  Let $pi$ be any insertion-local minimum (by Lemma 1, its prefix is sorted nondecreasingly and $Delta_"ins" >= 0$) and let $pi^*$ be any global optimum (by Proposition 1, $a_(pi^*_n) = A$ and its prefix is sorted nondecreasingly). We evaluate the integer weight sums $g_pi (u)$ and $g_(pi^*) (u)$ on each of the three disjoint intervals partitioning $(0, infinity)$:

  - *Interval $0 < u <= B$:* Since $B <= A$, the final job satisfies $a >= u$ in both $pi$ and $pi^*$, contributing weight $1$. The remaining $r(u) - 1$ jobs with $a_i >= u$ occupy the rightmost $r(u) - 1$ prefix slots in both sorted prefixes, contributing weights $2, 3, dots, r(u)$. Thus
    $ g_pi (u) = g_(pi^*) (u) = 1 + 2 + dots + r(u) = (r(u)(r(u) + 1)) / 2. $
  - *Interval $B < u <= A$* (empty if $A = B$): In $pi$, $a_(pi_n) = B < u$ contributes $0$, so all $r(u)$ jobs with $a_i >= u$ occupy the rightmost $r(u)$ prefix slots, contributing weights $2, 3, dots, r(u) + 1$:
    $ g_pi (u) = sum_(w=2)^(r(u)+1) w = ((r(u)+1)(r(u)+2)) / 2 - 1 = (r(u)(r(u) + 3)) / 2. $
    In $pi^*$, $a_(pi^*_n) = A >= u$ contributes weight $1$ and the remaining $r(u) - 1$ jobs occupy prefix weights $2, dots, r(u)$, so $g_(pi^*) (u) = r(u)(r(u)+1) slash 2$. Subtracting gives
    $ g_pi (u) - g_(pi^*) (u) = (r(u)(r(u)+3) - r(u)(r(u)+1)) / 2 = r(u). $
  - *Interval $u > A$:* Since $B <= A < u$, the last job contributes $0$ in both $pi$ and $pi^*$. In both schedules, all $r(u)$ jobs with $a_i >= u$ occupy prefix weights $2, dots, r(u)+1$, so
    $ g_pi (u) = g_(pi^*) (u) = (r(u)(r(u) + 3)) / 2 = 2 r(u) + (r(u)(r(u) - 1)) / 2. $

  Integrating $g_pi (u) - g_(pi^*) (u)$ over $(0, infinity)$ yields $F(pi) - F^* = integral_B^A r(u) dif u$. Next, notice that
  $ integral_A^infinity r(u) dif u = integral_A^infinity sum_(i=1)^n bb(1)_(a_i >= u) dif u = sum_(i=1)^n (a_i - A)_+ = (A - B) + Delta_"ins". $
  Doubling $g_pi (u)$ on $(A, infinity)$ and integrating therefore yields
  $ integral_A^infinity 2 g_pi (u) dif u = 4 integral_A^infinity r(u) dif u + integral_A^infinity r(u)(r(u) - 1) dif u = 4(A - B) + 4 Delta_"ins" + integral_A^infinity r(u)(r(u) - 1) dif u. $
  Now assemble $7 F^* - 5 F(pi) = 2 F(pi) - 7 (F(pi) - F^*)$ across all three intervals:
  $ 7 F^* - 5 F(pi) = 2 sum_(j=1)^n b_j + integral_0^B r(r+1) dif u + integral_B^A (r(r+3) - 7 r) dif u + 4(A - B) + 4 Delta_"ins" + integral_A^infinity r(r-1) dif u. $
  Writing $4(A - B) = integral_B^A 4 dif u$ and combining it with the integrand on $(B, A)$ gives the exact square
  $ r(r + 3) - 7 r + 4 = r^2 - 4 r + 4 = (r - 2)^2, $
  proving the five-term identity in full generality (including $A = B$, where the $(B, A)$ integral vanishes).

  *Part 2 (Strictness and non-attainment).* Because $r(u)$ takes integer values in ${0, 1, dots, n}$, we have $r(u)(r(u) - 1) >= 0$ and $(r(u) - 2)^2 >= 0$ everywhere, and $Delta_"ins" >= 0$ by Lemma 1. On $(0, min_j a_j] subset.eq (0, B]$, every job has $a_i >= u$, so $r(u) = n$ and
  $ integral_0^B r(u)(r(u) + 1) dif u >= integral_0^(min_j a_j) n(n + 1) dif u = n(n + 1) min_j a_j. $
  Combining this with $2 sum_(j=1)^n b_j > 0$ gives $7 F^* - 5 F(pi) >= 2 sum_(j=1)^n b_j + n(n+1) min_j a_j > 0$. Even if zero durations $a_j, b_j >= 0$ were permitted with $F^* > 0$ and $min_j a_j >= max_j b_j$: any suboptimal local minimum requires $A > B$, hence $sum_i (a_i - A)_+ >= A - B > 0$, so there exists an ineligible job $i in.not E$ with $b_i > b_min >= 0$; then $min_j a_j >= max_j b_j >= b_i > 0$, so $7 F^* - 5 F(pi) >= n(n+1) min_j a_j > 0$ still holds strictly.

  *Part 3 (Sharpness and reachability).*
  - *$n <= 2$:* If $n = 2$ and $A > B$, the sole prefix job has $a = A$, so $sum_i (a_i - A)_+ = 0 < A - B$, violating Lemma 1. Hence $A = B$ and $F(pi) = F^*$.
  - *$n = 3$ (arbitrary strict local minimum):* For integer $s >= 2$, take $(a_1, b_1) = (2s + 3, 2)$, $(a_2, b_2) = (s + 2, 1)$, $(a_3, b_3) = (2, 1)$. Here $min a = 2 = max b$, $E = {2, 3}$, and $pi = (2, 1, 3)$ has strictly sorted prefix $(s + 2, 2s + 3)$ and $Delta_"ins" = (s + 1) - s = 1 > 0$. By Lemma 1, $pi$ is a strict local minimum with $F(2, 1, 3) = 3(s+2) + 2(2s+3) + 2 + 4 = 7 s + 18$, whereas the unique optimum is $(3, 1, 2)$ with $F^* = 3(2) + 2(2s+3) + (s+2) + 4 = 5 s + 18$. Thus $F slash F^* = (7 s + 18) slash (5 s + 18) -> 7 slash 5$ as $s -> infinity$. (Meanwhile, Theorem 5 proves that Johnson best-insertion always solves $n = 3$ optimally.)
  - *$n = 4$ (one-move Johnson descent):* Take $a = t + (2 s, s, 0, 1)$ and $0 < b_2 = b_4 < b_3 < b_1 <= t$ with integer $s >= 2$. Applying Theorem 2 below with $z = t, g = 1, h = s - 1, m = s > h$, Johnson's order #ord("1324") moves uniquely to the strict local minimum #ord("3214") in $1$ move, with $K = 10 t + sum_j b_j$, $F(#ord("3214")) = K + 7 s + 1$, and $F^* = F(#ord("3412")) = K + 5 s + 3$. Holding $t, b$ fixed and letting $s -> infinity$ yields $F slash F^* -> 7 slash 5$ and $(F - F^*) slash F -> 2 slash 7$.
  - *Every $n >= 4$ (one-move Johnson descent):* Fix $n >= 4$, set $M := 2 n$, and let $s >= 2$ be an integer. Define $n - 4$ front padding jobs $j = 1, dots, n - 4$ with $(a_j, b_j) = (n + j, n + 1 - j)$ (note $b_1 = n > dots > b_(n-4) = 5$ and $a_1 = n + 1 < dots < a_(n-4) = 2 n - 4 < M$) and four core jobs
    $ (a_(n-3), b_(n-3)) = (M + 2 s, 4), quad (a_(n-2), b_(n-2)) = (M + s, 1), quad (a_(n-1), b_(n-1)) = (M, 3), quad (a_n, b_n) = (M + 1, 1). $
    Then $min a = n + 1 > n = max b$, $E = {n - 2, n}$, and Johnson's order is
    $ pi^((0)) = (1, dots, n - 4, space n - 3, space n - 1, space n - 2, space n). $
    Consider any feasible insertion from $pi^((0))$. Moving any padding job $j <= n - 4$ left crosses strictly smaller $a$-values, and moving it right crosses strictly larger $a$-values; either move strictly increases $F$. Moving any core job $c in {n-3, n-1, n-2, n}$ left to a position $q <= n - 4$ crosses padding jobs with $a < M <= a_c$, strictly worsening $F$ compared to stopping at position $n - 3$. Hence every best improving feasible insertion from $pi^((0))$ leaves $(1, dots, n - 4)$ fixed and acts purely within the final four positions, where cost differences match the $n = 4$ instance with $z = M, g = 1, h = s - 1, m = s$. By Theorem 2, moving job $n - 3$ to position $n - 1$ is uniquely best, producing
    $ pi_"trap" = (1, dots, n - 4, space n - 1, space n - 2, space n - 3, space n). $
    Its prefix is strictly increasing ($n + 1 < dots < 2 n - 4 < M < M + s < M + 2 s$) and $Delta_"ins" = s - (s - 1) = 1 > 0$, so by Lemma 1 it is a strict local minimum reached in $1$ move (identical for uncapped and $n$-capped descent). As $s -> infinity$ for fixed $n$, $F(pi_"trap") = C_n + 7 s$ and $F^* = C_n^* + 5 s$, where $C_n, C_n^*$ depend only on $n$; thus $F(pi_"trap") slash F^* -> 7 slash 5$.
]

*Why $7 slash 5$ is the exact ceiling (structural reading of the identity).* Approaching $F slash F^* = 7 slash 5$ forces all five nonnegative terms in Theorem 1 to be $o(F)$ simultaneously: $n^2 B = o(A - B)$, $r(u) = 2$ on almost all of $(B, A]$, $Delta_"ins" = o(A - B)$, and $r(u) = 1$ on almost all of $(A, a_max]$. That pins down the unique extremal geometry: just *two* large jobs of durations near $A$ and $2 A$ sit directly ahead of an eligible last job of tiny duration $B$, while every remaining job has duration $O(B)$ (Figure 1A).

#figure(
  image("figures/fig1_layer_cake.svg", width: 100%),
  caption: [Layer-cake comparison of the extremal local-minimum geometries in the two dominant-machine regimes. *A.* Under first-machine dominance ($min a >= max b$), the blocking job of length $a_max approx 2 A$ above $A$ pays weight $2$ inside $F^*$, bounding $F slash F^*$ strictly below $(5 + 2) slash (3 + 2) = 7 slash 5$ for all $n$. *B.* Under second-machine dominance ($min b >= max a$, Section 5), $n - 2$ arbitrarily tiny blocking jobs below $B^*$ cost $approx 0$ inside $F^*$ while creating a barrier of $(n - 2) B^*$, letting $F slash F^*$ grow linearly as $(n^2 - n + 1) slash (2 n - 1) ~ n slash 2$.],
)

// ============================================================================
// SECTION 3: FOUR-PARAMETER GENERALIZATION OF PROPOSITION 2 (THEOREM 2)
// ============================================================================

= Four-Parameter Generalization of Proposition 2

The one-parameter four-job counterexample family (Proposition 2 of the companion computational draft) sets $a = t + (4 d, 2 d, 0, d)$ and $0 < b_2 = b_4 < b_3 < b_1 <= t$, yielding gap $2 d$, escape rise $d$, and family savings limit $2 slash 15$. Relaxing the single step parameter $d$ to three independent spacings $(g, h, m)$ shows that the suboptimality gap and the insertion-only escape rise can be tuned completely independently.

#envbox("Theorem", "2", title: [Four-parameter family with independent gap and escape rise])[
  Let $n = 4$ and let positive real durations satisfy
  $ 0 < b_2 = b_4 < b_3 < b_1 <= z = a_3 < c = a_4 < x = a_2 < y = a_1. $
  Define the positive spacings $g := c - z > 0$, $h := x - c > 0$, and $m := y - x > 0$. Whenever $m >= h$:
  1. Johnson's order is #ord("1324"), and #ord("3214") is its *unique* best makespan-preserving insertion neighbor.
  2. #ord("3214") is a makespan-preserving insertion-local minimum—*strict* iff $m > h$ (at $m = h$, #ord("3142") is the unique neutral feasible neighbor, and strict best-insertion still terminates at #ord("3214")).
  3. The unique global optimum is #ord("3412") (attained by a single pair exchange of positions $2$ and $4$), with exact suboptimality gap $F(#ord("3214")) - F(#ord("3412")) = 2 h$.
  4. Across *all* paths in the $12$-vertex makespan-preserving insertion graph $G_"ins"$ from #ord("3214") to #ord("3412"), the exact minimax temporary increase equals Hajek's depth and is
     $ H_"ins" (#ord("3214")) = "depth"(#ord("3214")) = m - h, $
     attained by the two-insertion path $#ord("3214") -> #ord("3142") -> #ord("3412")$.
  5. Reversing the initial Johnson tie starts at #ord("1342"), from which one best insertion reaches #ord("3412"). Even from #ord("1324"), the non-greedy path $#ord("1324") -> #ord("1342") -> #ord("3412")$ strictly decreases $F$ at every step (by $h$, then $g + 2 h + 2 m$).
]

#proof[
  Since $b_1 <= z = min_j a_j$, Proposition 1 applies with $E = {2, 4}$, so the $12$ feasible orders are precisely the $6$ ending in `4` and the $6$ ending in `2`. Because $a_j > b_j$ for all four jobs and $b_1 > b_3 > b_2 = b_4$ with label tie $2 < 4$, Johnson's order is #ord("1324").

  Put $F_"trap" := F(#ord("3214")) = 4 z + 3 x + 2 y + c + sum_(j=1)^4 b_j$. Substituting $c = z + g$, $x = z + g + h$, and $y = z + g + h + m$ into $F(q) = 4 a_(q_1) + 3 a_(q_2) + 2 a_(q_3) + a_(q_4) + sum_j b_j$ yields the exact cost differences $F(q) - F_"trap"$ for all $7$ feasible insertion neighbors of #ord("1324") and all $5$ feasible insertion neighbors of #ord("3214"):

  #figure(
    table(
      columns: (0.8fr, 1.35fr, 0.9fr, 0.2fr, 0.8fr, 1.35fr, 1.15fr),
      align: (left, right, left, center, left, right, left),
      [From `1324`], [$F(q) - F(#ord("3214"))$], [Sign ($m >= h$)], [], [From `3214`], [$F(q) - F(#ord("3214"))$], [Sign ($m >= h$)],
      [*`3214`*], [*$0$*], [*unique min*], [], [`2314`], [$g + h$], [$> 0$],
      [`3124`], [$m$], [$> 0$], [], [`2134`], [$2 g + 2 h + m$], [$> 0$],
      [`1234`], [$2 g + 2 h + 2 m$], [$> 0$], [], [`3124`], [$m$], [$> 0$],
      [`2134`], [$2 g + 2 h + m$], [$> 0$], [], [*`3142`*], [*$m - h$*], [*$>= 0$ ($> 0$ iff $m > h$)*],
      [`1342`], [$g + 2 m$], [$> 0$], [], [`1324`], [$g + h + 2 m$], [$> 0$],
      [`4132`], [$2 g + m - h$], [$> 0$], [], [], [], [],
      [`1432`], [$2 g + 2 m$], [$> 0$], [], [], [], [],
    ),
    caption: [Exact closed-form cost offsets relative to $F(#ord("3214"))$ for every feasible insertion neighbor of #ord("1324") and #ord("3214").],
  )

  Let us verify the two key entries explicitly:
  $ F(#ord("4132")) - F(#ord("3214")) = (4 c + 3 y + 2 z + x) - (4 z + 3 x + 2 y + c) = 2(c - z) + (y - x) - (x - c) = 2 g + m - h > 0, $
  $ F(#ord("3142")) - F(#ord("3214")) = (4 z + 3 y + 2 c + x) - (4 z + 3 x + 2 y + c) = (y - x) - (x - c) = m - h >= 0. $
  Moreover, $F(#ord("1324")) - F(#ord("3214")) = (4 y + 3 z + 2 x + c) - (4 z + 3 x + 2 y + c) = (y - z) + (y - x) = g + h + 2 m > 0$. This proves Parts 1 and 2. For Part 3, $A = x > c$ and $z < c < y$, so Proposition 1 gives the unique global optimum #ord("3412"), with $F(#ord("3214")) - F(#ord("3412")) = (3 x + c) - (3 c + x) = 2(x - c) = 2 h$.

  *Part 4 (All-paths lower and upper bound on escape rise).* Let $gamma = (p_0, p_1, dots, p_L)$ be *any* path in $G_"ins"$ from $p_0 = #ord("3214")$ to any feasible order $p_L$ with $F(p_L) < F_"trap"$ (in particular, to $p_L = #ord("3412")$). Because #ord("3214") has strictly sorted prefix $(z, x, y)$, it is the unique minimizer among all $6$ feasible orders ending in `4`. Thus $p_L$ must end in `2`. Let $r in {0, dots, L - 1}$ be the *first* index where $p_r$ ends in `4` and $p_(r+1)$ ends in `2`. A single insertion changes the final job from `4` to `2` in only two ways:
  - *Type I (move job `2` to position 4):* job `4` shifts from position 4 to position 3, so $p_(r+1)$ ends in `42`, forcing $p_(r+1) in {#ord("3142"), #ord("1342")}$. From Table 3, $F(#ord("3142")) - F_"trap" = m - h$ and $F(#ord("1342")) - F_"trap" = g + 2 m > m - h$, so $F(p_(r+1)) - F_"trap" >= m - h$.
  - *Type II (move job `4` out of position 4):* the old position-3 job becomes last, so $p_r$ must end in `24`, forcing $p_r in {#ord("3124"), #ord("1324")}$. Already *before* the transition, $F(#ord("3124")) - F_"trap" = m > m - h$ (as $h > 0$) and $F(#ord("1324")) - F_"trap" = g + h + 2 m > m - h$, so $F(p_r) - F_"trap" > m - h$.

  Hence every path from #ord("3214") to any strictly better feasible order reaches peak excess at least $m - h$. The two-step path $#ord("3214") -> #ord("3142") -> #ord("3412")$ has values $F_"trap" -> F_"trap" + (m - h) -> F_"trap" - 2 h$, matching the lower bound and proving $H_"ins" (#ord("3214")) = "depth"(#ord("3214")) = m - h$.

  *Part 5.* From #ord("1342"), moving job `1` to position 3 yields the unique optimum #ord("3412") in one move, with decrease $F(#ord("1342")) - F(#ord("3412")) = (4 y + 3 z + 2 c + x) - (4 z + 3 c + 2 y + x) = (y - z) + (y - c) = g + 2 h + 2 m > 0$. From #ord("1324"), moving job `2` to position 4 yields #ord("1342") with decrease $F(#ord("1324")) - F(#ord("1342")) = (2 x + c) - (2 c + x) = x - c = h > 0$.
]

#figure(
  image("figures/fig2_prop2_landscape.svg", width: 95%),
  caption: [Cost landscape of the four-parameter family (Theorem 2). Setting $g = h = d, m = 2 d$ recovers Proposition 2 of the draft (gap $2 d$, rise $d$, limit $2 slash 15$); setting $g = 1, h = s - 1, m = s$ approaches the sharp $2 slash 7$ ($7 slash 5$) limit with rise $1$; setting $g = h = 1$ and $m -> infinity$ makes barrier/gap $= (m - 1) slash 2$ arbitrarily large.],
)

// ============================================================================
// SECTION 4: CONVERGED DESCENT VS. THE n-MOVE CAP (THEOREM 3)
// ============================================================================

= Converged Descent vs. the $n$-Move Cap in First-Machine Dominance

In $n$-move-capped implementations of best-improvement insertion (which terminate after at most $n$ accepted moves to preserve an $O(n^4)$ worst-case budget), none of the 1,000 benchmark cases in the companion computational draft reached that cap (max observed moves $= 4$). Nevertheless, Theorem 1 is a guarantee on *true local minima* and *cannot be transferred silently to $n$-capped trajectories*.

#envbox("Theorem", "3", title: [Johnson best-insertion in FMD can exceed the $n$-move cap])[
  Within the strict first-machine-dominant class $min_j a_j > max_j b_j$, greedy best-improvement makespan-preserving insertion from Johnson's order does *not* always converge within $n$ accepted moves:
  1. *($n = 8$, small integer instance)* For the positive integer instance
     $ a = (210, 211, 173, 29, 17, 16, 20, 18), quad b = (3, 7, 1, 6, 1, 1, 1, 7), $
     Johnson's order #ord("28413567") ($M^* = 695$, $F = 3860$) requires *9 accepted moves* to converge to the global optimum #ord("65874123") ($F^* = 1823$). The $8$-move cap halts at #ord("65874213") ($F = 1824$), which is *not* a local minimum (swapping jobs `2` and `1` lowers $F$ by $1$).
  2. *($n = 15$, unique eligible last job $|E| = 1$)* For
     $ a = (27614, 97504, 7921, 9190, 19771, 1376, 766, 3777, 694, 2741, 824, 326626, 19785, 1600, 17), $
     $ b = (15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1), $
     job $15$ is the sole eligible last job, so *every* true insertion-local minimum is globally optimal ($F^* = "1,528,967"$). Yet Johnson's order $(1, 2, dots, 15)$ requires *16 accepted moves* to converge, so the $15$-move cap terminates strictly suboptimal at $F = "1,528,981"$ (gap $14$, not a local minimum).
]

*Why an element moves twice.* Greedy best-insertion chooses the largest immediate reduction in $sum (n - k + 1) a_(pi_k)$, which can pull a medium-small job past a huge job and *overshoot* even smaller jobs sitting earlier in the sequence. Once the huge job moves right, the overshooting job is inverted with the smaller jobs and must move *back right*. This is visible directly in steps 4 and 6 of the $8$-job witness below (verified in exact integer arithmetic by `verify_bounds.py`):

#figure(
  table(
    columns: (0.45fr, 0.85fr, 2.25fr, 0.55fr, 1.80fr),
    align: (right, center, left, right, left),
    [Step], [Order], [First-machine times $(a_(pi_1), dots, a_(pi_8))$], [$F$], [Accepted move ($M^* = 695$)],
    [0], [`28413567`], [$(211, 18, 29, 210, 173, 17, 16, 20)$], [3860], [Johnson start ($E = {3, 5, 6, 7}$)],
    [1], [`84135627`], [$(18, 29, 210, 173, 17, 16, 211, 20)$], [3057], [job `2` ($1 -> 7$, gain $803$)],
    [2], [`84156273`], [$(18, 29, 210, 17, 16, 211, 20, 173)$], [2629], [job `3` ($4 -> 8$, eligible, gain $428$)],
    [3], [`84562713`], [$(18, 29, 17, 16, 211, 20, 210, 173)$], [2053], [job `1` ($3 -> 7$, overshoots `2`, gain $576$)],
    [4], [`87456213`], [$(18, 20, 29, 17, 16, 211, 210, 173)$], [1860], [job `7` ($6 -> 2$, overshoots `5,6`, gain $193$)],
    [5], [`87564213`], [$(18, 20, 17, 16, 29, 211, 210, 173)$], [1835], [job `4` ($3 -> 5$, gain $25$)],
    [6], [`85674213`], [$(18, 17, 16, 20, 29, 211, 210, 173)$], [1828], [job `7` ($2 -> 4$, moves back right, gain $7$)],
    [7], [`56874213`], [$(17, 16, 18, 20, 29, 211, 210, 173)$], [1825], [job `8` ($1 -> 3$, gain $3$)],
    [*8*], [*`65874213`*], [$(16, 17, 18, 20, 29, 211, 210, 173)$], [*1824*], [*job `5` ($1 -> 2$, gain $1$); $n$-cap stops here*],
    [9], [`65874123`], [$(16, 17, 18, 20, 29, 210, 211, 173)$], [1823], [job `2` ($6 -> 7$, gain $1$); global optimum],
  ),
  caption: [Complete 9-move trace of the $8$-job first-machine-dominant witness of Theorem 3. Notice also that step gains are not monotone ($428 < 576$ between steps 2 and 3).],
)

The same overshooting phenomenon occurs in pure unconstrained sorting of $sum (n - k + 1) a_(pi_k)$ (e.g., $24$ moves for $n = 20$), and in FMD we observed trajectories of length $12$ ($n = 10$), $17$ ($n = 15$), and $23$ ($n = 20$). Whether an $n$-capped FMD trajectory can ever exceed $F slash F^* = 7 slash 5$ remains open (Section 8.2).

// ============================================================================
// SECTION 5: REVERSE-DOMINANCE CLASS (THEOREMS 4A, 4B, 4C)
// ============================================================================

= Reverse-Dominance Class ($min_j b_j >= max_j a_j$): Breakdown of $7 slash 5$

We now turn to the opposite dominance class, $min_j b_j >= max_j a_j$ (machine 2 uniformly slower). Once machine 2 begins at $a_(pi_1)$, induction yields $C_k (pi) = a_(pi_1) + sum_(h=1)^k b_(pi_h)$ (T'Kindt, Gupta & Billaut ORP3 2001, Theorem 3):
$ M(pi) = a_(pi_1) + sum_(j=1)^n b_j, quad F(pi) = n a_(pi_1) + sum_(k=1)^n (n - k + 1) b_(pi_k). $
Let $a_min := min_j a_j$, $E_1 := {j : a_j = a_min}$ (the nonempty set of *eligible first jobs*), and $B^* := min_(j in E_1) b_j$. A schedule $pi$ is feasible iff $pi_1 in E_1$, and attains $F^*$ iff $pi_1 in E_1$ has $b_(pi_1) = B^*$ and the suffix satisfies $b_(pi_2) <= dots <= b_(pi_n)$. Because $a_j <= b_j$ for every job, Johnson's rule places every job in $U$ sorted by nondecreasing $a_j$, so $E_1$ always occupies positions $1, dots, |E_1|$ of Johnson's order.

== Exact Local-Minimum Bound: Linear Growth in $n$

#envbox("Lemma", "2", title: [Exact characterization of RMD insertion-local minima])[
  Assume $min_j b_j >= max_j a_j$ and let $pi$ be feasible ($pi_1 in E_1$) with $B_1 := b_(pi_1) >= B^*$. Define
  $ Delta_"ins" (pi) := sum_(i=1)^n (B^* - b_i)_+ - (B_1 - B^*). $
  Then $pi$ is a makespan-preserving insertion-local minimum iff $b_(pi_2) <= dots <= b_(pi_n)$ and $Delta_"ins" (pi) >= 0$ (and when $B_1 > B^*$, a *strict* local minimum iff $b_(pi_2) < dots < b_(pi_n)$ and $Delta_"ins" (pi) > 0$).
]

#proof[
  Adjacent suffix swaps force $b_(pi_2) <= dots <= b_(pi_n)$ (strictly increasing for a strict minimum). Moving an eligible suffix job $pi_p in E_1$ ($p >= 2$) to position 1 shifts $pi_1, dots, pi_(p-1)$ one slot right (weight $-1$ each) and increases $pi_p$'s weight by $p - 1$:
  $ F(pi') - F(pi) = (p - 1) b_(pi_p) - B_1 - sum_(k=2)^(p-1) b_(pi_k) = sum_(k=2)^(p-1) (b_(pi_p) - b_(pi_k)) - (B_1 - b_(pi_p)). $
  By suffix monotonicity and $B_1 >= b_(pi_p)$ (so $(b_(pi_p) - B_1)_+ = 0$), this equals $psi(b_(pi_p)) := sum_(i=1)^n (b_(pi_p) - b_i)_+ - (B_1 - b_(pi_p))$, which is *strictly increasing* in $b_(pi_p)$ and therefore minimized at $b_(pi_p) = B^*$, where $psi(B^*) = Delta_"ins" (pi)$. Finally, if $B_1 > B^*$ and $Delta_"ins" (pi) >= 0$, then $sum_i (B^* - b_i)_+ >= B_1 - B^* > 0$, so $b_(pi_2) = min_i b_i < B^* = min_(j in E_1) b_j$, forcing $pi_2 in.not E_1$ and making any rightward move of $pi_1$ infeasible.
]

#envbox("Theorem", "4A", title: [Sharp $n$-dependent locality bound in reverse dominance], color: red)[
  Let $n >= 2$ and let positive real durations $a_j, b_j > 0$ satisfy $min_j b_j >= max_j a_j$. For every makespan-preserving insertion-local minimum $pi$, let $r(u) := hash{i : b_i >= u}$ for $u > 0$. Then:
  1. *(Exact layer-cake identities)*
     $ F(pi) - F^* = integral_(B^*)^(B_1) (n - r(u)) dif u, $
     $ (n^2 - n + 1) F^* - (2 n - 1) F(pi) &= (n - 1)(n - 2) n a_min + (n^2 - 1) Delta_"ins" (pi) \
       &quad + integral_0^(B^*) (n - 1)/2 (r(u) - 2) ((n - 2)(r(u) + 1) + 2(n + 1)) dif u \
       &quad + integral_(B^*)^(B_1) (r(u) - 1)/2 ((n - 1)(n - 2)(r(u) + 2) + 2(2 n - 1)) dif u \
       &quad "" + (n - 1)(n - 2) integral_(B_1)^infinity (r(u)(r(u) + 1))/2 dif u. $
  2. *(Strict bound)* For $n = 2$, $F(pi) = F^*$. For every $n >= 3$, every term on the right-hand side is nonnegative and $(n-1)(n-2) n a_min > 0$, proving strictly
     $ F(pi) / F^* < (n^2 - n + 1) / (2 n - 1) = n/2 - 1/4 + 3 / (4(2 n - 1)), quad (F(pi) - F^*) / F(pi) < ((n - 1)(n - 2)) / (n^2 - n + 1). $
     In particular, the $7 slash 5$ bound holds at $n = 3$ ($7 slash 5$) and *fails for every $n >= 4$* ($n=4$: $13 slash 7 approx 1.857$; $n=5$: $7 slash 3 approx 2.333$; $n -> infinity$: $~ n slash 2$).
  3. *(Exact tightness for every $n >= 3$)* Set $a = (1, 1, 2, dots, 2)$, $b_j = j - 1$ for $j = 3, dots, n$, $b_2 = S$, and $b_1 = (n - 1) S - sum_(j=3)^n (j - 1) - 1$ for large integer $S$. Then $pi = (1, 3, 4, dots, n, 2)$ is a *strict* local minimum ($Delta_"ins" = 1$) with $lim_(S -> infinity) F(pi) slash F^* = (n^2 - n + 1) slash (2 n - 1)$.
]

#proof[
  Write $F(sigma) = n a_min + integral_0^infinity h_sigma (u) dif u$ with $h_sigma (u) := sum_(k=1)^n (n - k + 1) bb(1)_(b_(sigma_k) >= u)$. Evaluate $h_pi (u)$ and $h_(pi^*) (u)$ across the three intervals:
  - *$0 < u <= B^*$:* Both $pi_1$ and $pi^*_1$ have $b >= u$ (weight $n$), and the remaining $r(u) - 1$ jobs with $b_i >= u$ occupy the rightmost suffix slots (weights $1, dots, r(u) - 1$), giving $h_pi (u) = h_(pi^*) (u) = n + r(u)(r(u) - 1) slash 2$. Note that whenever $B_1 > B^*$, both $pi_1$ and $j^*$ satisfy $b >= u$, so $r(u) >= 2$ on $(0, B^*]$.
  - *$B^* < u <= B_1$:* In $pi$, $b_(pi_1) = B_1 >= u$ (weight $n$) and $r(u) - 1$ suffix jobs take weights $1, dots, r(u) - 1$, giving $h_pi (u) = n + r(u)(r(u) - 1) slash 2$. In $pi^*$, $b_(pi^*_1) = B^* < u$, so all $r(u)$ jobs occupy weights $1, dots, r(u)$, giving $h_(pi^*) (u) = r(u)(r(u) + 1) slash 2$. Subtracting yields $h_pi (u) - h_(pi^*) (u) = n - r(u)$, and $b_(pi_1) = B_1 >= u$ ensures $r(u) >= 1$ on $(B^*, B_1]$.
  - *$u > B_1$:* Neither first job has $b >= u$, so $h_pi (u) = h_(pi^*) (u) = r(u)(r(u) + 1) slash 2$.

  Integrating $h_pi - h_(pi^*)$ gives $F(pi) - F^* = integral_(B^*)^(B_1) (n - r(u)) dif u$. Furthermore,
  $ integral_0^(B^*) (n - r(u)) dif u = integral_0^(B^*) sum_(i=1)^n bb(1)_(b_i < u) dif u = sum_(i=1)^n (B^* - b_i)_+ = (B_1 - B^*) + Delta_"ins" (pi), $
  so $(n^2 - 1)(B_1 - B^*) + (n^2 - 1) Delta_"ins" (pi) = integral_0^(B^*) (n^2 - 1)(n - r(u)) dif u$. Now rewrite $(n^2 - n + 1) F^* - (2 n - 1) F(pi) = (n - 1)(n - 2) F^* - (2 n - 1)(F(pi) - F^*)$, subtract $(n^2 - 1)(n - r)$ on $(0, B^*]$, and add $(n^2 - 1)$ on $(B^*, B_1]$ (leaving $(n^2 - 1) Delta_"ins" (pi)$ explicitly). The two integrands simplify by direct expansion:
  $ (n-1)(n-2)(n + (r(r-1))/2) - (n^2 - 1)(n - r) &= (n - 1) [ (n-2)/2 (r^2 - r - 2) + (n+1)(r - 2) ] \
    &= (n-1)/2 (r - 2) ((n-2)(r + 1) + 2(n + 1)), $
  $ (n-1)(n-2) (r(r+1))/2 + (n^2 - 1) - (2 n - 1)(n - r) &= (n-1)(n-2) (r^2 + r - 2)/2 + (2 n - 1)(r - 1) \
    &= (r - 1)/2 ((n-1)(n-2)(r + 2) + 2(2 n - 1)). $
  (Checking $r = 2$ in the first: $(n-1)(n-2)(n+1) - (n^2-1)(n-2) = 0$; checking $r = 1$ in the second: $(n-1)(n-2) + (n^2-1) - (2n-1)(n-1) = (n-1)((n-2)+(n+1)-(2n-1)) = 0$.) This proves Part 1 (for $B_1 = B^*$ as well, since both sides reduce identically to $(n-1)(n-2) F^*$).

  For Part 2, when $n = 2$, $B_1 > B^*$ implies $r(u) = 2$ on $(0, B^*]$, so $sum_i (B^* - b_i)_+ = 0 < B_1 - B^*$, impossible by Lemma 2. When $n >= 3$: if $B_1 = B^*$ then $F(pi) = F^*$; if $B_1 > B^*$ then $r(u) >= 2$ on $(0, B^*]$ and $r(u) >= 1$ on $(B^*, B_1]$, so every term in Part 1 is nonnegative and $(n-1)(n-2) n a_min > 0$.

  For Part 3, for $S > sum_(j=3)^n (j - 1) + n$, $min b = 2 = max a$, the suffix $(2, 3, dots, n - 1, S)$ is strictly increasing, and $Delta_"ins" (pi) = 1 > 0$, so Lemma 2 certifies a strict local minimum. Evaluating $F(pi) = n b_1 + 1 dot b_2 + O(1) = (n^2 - n + 1) S + O(1)$ and $F^* = n b_2 + 1 dot b_1 + O(1) = (2 n - 1) S + O(1)$ yields the exact limit.
]

== Refutation of $7 slash 5$ for Johnson Descent in RMD, and Constant Bound for $|E_1| = 2$

Because Johnson's order places all of $E_1$ at the front, the arbitrary local minima of Theorem 4A are not directly reached. Nevertheless, the $7 slash 5$ bound *still fails* for Johnson best-insertion descent (both uncapped and $n$-capped) starting at $n = 6$.

#envbox("Theorem", "4B", title: [Explicit two-move Johnson refutation of $7 slash 5$ in RMD for every $n >= 6$], color: red)[
  For any integer $k >= 3$ ($n = k + 3 >= 6$), define $T := sum_(j=5)^(k+3) j = (k - 1)(k + 8) slash 2$ and choose any integer $S >= 2 T + 10$. Set
  $ M := (k + 1) S - T - 5, quad L := k M - 2 S - 2 T + 4 k + 5, $
  and define the $n$-job instance with $min_j b_j = 4 = max_j a_j$:
  - Job $1$: $(1, M)$; #h(0.8em) Job $2$: $(1, S)$; #h(0.8em) Jobs $3, dots, k + 1$: $(2, j + 2)$ (i.e., $b_j = 5, 6, dots, k + 3$);
  - Job $k + 2$: $(3, L)$; #h(0.8em) Job $k + 3$: $(4, 4)$.

  Then from Johnson's order $(1, 2, dots, n)$, both uncapped and $n$-capped best-insertion take *exactly two moves* and stop at the strict insertion-local minimum $pi_"trap" = (1, k + 3, 3, 4, dots, k + 1, 2, k + 2)$ (with exact insertion-only escape rise $1$), satisfying
  $ lim_(S -> infinity) F(pi_"trap") / F^* = (2 k + 3) / (k + 3) = (2 n - 3) / n = 2 - 3 / n, quad lim_(S -> infinity) (F(pi_"trap") - F^*) / F(pi_"trap") = (n - 3) / (2 n - 3). $
  In particular, at $k = 3$ ($n = 6$) and $S = 40$, the six-job integer instance
  $ (1, 144), space (1, 40), space (2, 5), space (2, 6), space (3, 347), space (4, 4) $
  follows $#ord("123456") -> #ord("162345") -> #ord("163425")$ ($M^* = 547$, $F = 1355$), a strict local minimum whose unique optimum is #ord("263415") ($F^* = 939$), giving
  $ F / F^* = 1355 / 939 approx 1.443024 > 7/5, quad (F - F^*) / F = 416 / 1355 approx 0.307011 > 2/7. $
]

#proof[
  Since $k >= 3$ and $S >= 2 T + 10$, we have $4 < 5 < dots < k + 3 < S < M < L$ (specifically, $M >= 3 S + 5 > S$ and $L = (k^2 + k - 2) S - (k + 2) T - k + 5 > M$) and $a_j <= b_j$ for all $j$, so Johnson's order is $(1, 2, dots, n)$ with $E_1 = {1, 2}$.

  *Step 0 from $(1, 2, 3, dots, k + 1, k + 2, k + 3)$* with $b$-sequence $(M, S, 5, dots, k + 3, L, 4)$: moving job $k + 3$ ($b = 4$) to position 2 preserves $1 in E_1$ first and yields gain
  $ G_0^* = (S - 4) + sum_(j=5)^(k+3) (j - 4) + (L - 4) = L + S + T - 4 k - 4 = k M - S - T + 1. $
  We check every other feasible insertion from $(1, 2, dots, n)$:
  - Moving job $k + 3$ to any position $q >= 3$ crosses a strict subset of jobs with $b > 4$, gaining $< G_0^*$ (position 1 is infeasible).
  - Moving job $k + 2$ ($L$) left loses (since $L$ is largest); moving it right to position $n$ crosses only $4$, gaining $L - 4 < G_0^*$ (since $S > 4$ and every $b_j >= 5$).
  - Moving any $j in {3, dots, k + 1}$ left to position $q >= 2$ crosses at most job $2$ ($S$) and smaller jobs $< b_j$, gaining at most $S - b_j < S < G_0^*$; moving it right crosses larger jobs and loses.
  - Moving job $2$ ($S$) to position 1 gains $M - S < k M - S - T + 1 = G_0^*$ (since $(k - 1) M >= 2 M > T$); moving job $2$ right gains at most $(k - 1) S - T < G_0^*$ before $L$ and loses past $L$.
  - Moving job $1$ ($M$) right (feasible because $2 in E_1$ becomes first): before $L$, since $M > S > b_j$, the gain strictly increases up to position $k + 1$, where $G(1 -> k + 1) = k M - S - T = G_0^* - 1 < G_0^*$. Passing $L > M$ reduces the gain at position $k + 2$, and moving all the way to position $n$ yields $G(1 -> n) = (k + 2) M - S - T - L - 4$. Comparing with $G_0^*$:
    $ G_0^* - G(1 -> n) = 2 L + 2 S + 2 T - 4 k - (k + 2) M = (k - 2) M - 2 S - 2 T + 4 k + 10. $
    Because $k >= 3$, $(k - 2) M >= M = (k + 1) S - T - 5 >= 4 S - T - 5$, so $G_0^* - G(1 -> n) >= 2 S - 3 T + 4 k + 5 >= T + 4 k + 25 > 0$.

  Hence moving job $k + 3$ to position 2 is uniquely best, producing $(1, k + 3, 2, 3, dots, k + 1, k + 2)$.

  *Step 1 from $(1, k + 3, 2, 3, dots, k + 1, k + 2)$* with $b$-sequence $(M, 4, S, 5, dots, k + 3, L)$: job $1$ can no longer move right (job $k + 3 in.not E_1$ cannot be first). Moving job $2$ ($S$) right past $3, dots, k + 1$ (to position $k + 2$, just before $L$) yields gain $G_1^* = (k - 1) S - T$. Checking all competing feasible moves:
  - Moving job $2$ to position 1 (feasible since $2 in E_1$) crosses $1$ ($M$) and $k + 3$ ($4$), gaining
    $ G(2 -> 1) = (M - S) - (S - 4) = M - 2 S + 4 = (k - 1) S - T - 1 = G_1^* - 1 < G_1^*. $
  - Moving job $2$ to any other position crosses a strict subset of ${3, dots, k + 1}$ or crosses $4$ left / $L$ right, gaining $< G_1^*$.
  - Moving any $j in {3, dots, k + 1}$ left to position $3$ gains at most $S - 5 < (k - 1) S - T = G_1^*$ (since $(k - 2) S >= S >= 2 T + 10 > T - 5$); all other moves of $j$, $k + 3$, or $k + 2$ lose or are infeasible.

  Thus moving job $2$ before $k + 2$ is uniquely best, reaching $pi_"trap" = (1, k + 3, 3, dots, k + 1, 2, k + 2)$.

  *Termination and asymptotic ratio.* The suffix of $pi_"trap"$ has strictly increasing $b$-values $(4, 5, dots, k + 3, S, L)$, and $Delta_"ins" (pi_"trap") = (S - 4) + ((k - 1) S - T) - (M - S) = +1 > 0$. By Lemma 2, $pi_"trap"$ is a strict local minimum (moving job $2$ to position 1 costs $+1$ and moving job $1$ before $L$ then reaches $pi^*$, so the exact escape rise is $1$). As $S -> infinity$ with $k$ fixed, $M = (k + 1) S + O(1)$ and $L = (k^2 + k - 2) S + O(1)$, so
  $ F(pi_"trap") &= ((k+3)(k+1) + 2 + (k^2 + k - 2)) S + O(1) = (2 k^2 + 5 k + 3) S + O(1) = (k + 1)(2 k + 3) S + O(1), \
    F^* &= ((k+3) + 2(k+1) + (k^2 + k - 2)) S + O(1) = (k^2 + 4 k + 3) S + O(1) = (k + 1)(k + 3) S + O(1). $
  Canceling $(k + 1) S$ gives $(2 k + 3) slash (k + 3) = (2 n - 3) slash n$.
]

Remarkably, although arbitrary RMD local minima grow as $~ n slash 2$, Johnson initialization with $|E_1| = 2$ prevents unbounded growth:

#envbox("Theorem", "4C", title: [Constant upper bound for RMD Johnson descent when $|E_1| = 2$], color: amber)[
  Under $min_j b_j >= max_j a_j$ with $|E_1| = 2$, uncapped Johnson best-insertion descent to convergence always satisfies
  $ F(pi_"end") / F^* < 3 quad <==> quad (F(pi_"end") - F^*) / F(pi_"end") < 2/3. $
]

#proof[
  Write $E_1 = {e_0, j^*}$ with $B_1 := b_(e_0) > B^* := b_(j^*)$ (if $pi_("end", 1) = j^*$ or $B_1 = B^*$, then $F(pi_"end") = F^*$). Let $sigma^((0)), dots, sigma^((T)) = pi_"end"$ be the descent trajectory, and let $t_0 in {0, dots, T}$ be the last step where position 1 became $e_0$ (so $sigma^((t))_1 = e_0$ for all $t >= t_0$). We claim $sigma^((t_0))_2 = j^*$:
  - If $t_0 = 0$, then $E_1 = {e_0, j^*}$ occupies positions 1 and 2 of Johnson's order, so $sigma^((0))_2 = j^*$.
  - If $t_0 > 0$, then $sigma^((t_0 - 1))_1 = j^*$. Could step $t_0 - 1 -> t_0$ move $j^*$ right to some $q >= 2$ while $e_0$ stood at position 2? No: moving $e_0$ from position 2 to $q$ is feasible (keeping $j^* in E_1$ first) and beats moving $j^*$ from 1 to $q$ by
    $ G(e_0 -> q) - G(j^* -> q) = sum_(r=3)^q (B_1 - b_(sigma_r)) - ( (B^* - B_1) + sum_(r=3)^q (B^* - b_(sigma_r)) ) = (q - 1)(B_1 - B^*) > 0. $
    Hence $e_0$ must have jumped left into position 1 at step $t_0 - 1 -> t_0$, shifting $j^*$ into position 2.

  At the final local minimum $sigma^((T))$, Lemma 2 implies $min_i b_i < B^*$, so $sigma^((T))_2 != j^*$. Hence there exists a *first* step $t^* >= t_0$ with $sigma^((t^*))_2 = j^*$ and $sigma^((t^* + 1))_2 != j^*$. Set $sigma := sigma^((t^*)) = (e_0, j^*, sigma_3, dots, sigma_n)$. Because $sigma^((t^* + 1))_1 = e_0$, the move at step $t^*$ cannot displace $e_0$ from position 1. Neither can it move $j^*$ right to any $q >= 3$, since moving $e_0$ from 1 to $q$ (feasible because $j^* in E_1$ becomes first) strictly beats moving $j^*$ from 2 to $q$ by $(q - 1)(B_1 - B^*) > 0$. And no ineligible job $sigma_j$ ($j >= 3$) can move to position 1. Therefore, step $t^*$ must insert some $sigma_j$ ($j >= 3$) into position 2, with gain
  $ G(sigma_j -> 2) = sum_(r=2)^(j-1) (b_(sigma_r) - b_(sigma_j)) < B^* + sum_(r=3)^n b_(sigma_r). $
  Because greedy chose $sigma_j -> 2$ over moving $e_0$ to position $n$ (feasible since $j^* in E_1$), whose gain is $(n - 1) B_1 - B^* - sum_(r=3)^n b_(sigma_r)$, we obtain
  $ B^* + sum_(r=3)^n b_(sigma_r) > (n - 1) B_1 - B^* - sum_(r=3)^n b_(sigma_r) quad ==> quad B^* + sum_(r=3)^n b_(sigma_r) > (n - 1)/2 B_1. $
  In $pi^*$, $j^*$ takes weight $n$ and every other job takes weight at least $1$, plus $n a_min > 0$, so
  $ F^* > n B^* + B_1 + sum_(r=3)^n b_(sigma_r) = (n - 1) B^* + B_1 + (B^* + sum_(r=3)^n b_(sigma_r)) > (n + 1)/2 B_1 + (n - 1) B^*. $
  Meanwhile, Theorem 4A gives $F(pi_"end") - F^* = integral_(B^*)^(B_1) (n - r(u)) dif u <= (n - 1)(B_1 - B^*)$. Therefore
  $ 2 F^* - (F(pi_"end") - F^*) > (n + 1) B_1 + 2(n - 1) B^* - (n - 1)(B_1 - B^*) = 2 B_1 + 3(n - 1) B^* > 0, $
  proving $F(pi_"end") < 3 F^*$.
]

#figure(
  image("figures/fig3_regime_scaling.svg", width: 95%),
  caption: [Exact worst-case scaling of $F slash F^*$ as a function of $n$ across regimes: dimension-free FMD ceiling $7 slash 5$ (Theorem 1), linear RMD local-minimum law $(n^2 - n + 1) slash (2 n - 1)$ (Theorem 4A), RMD two-move Johnson family $(2 n - 3) slash n$ with the $n = 6$ witness $1355 slash 939$ (Theorem 4B), and the constant RMD $|E_1| = 2$ Johnson upper bound $3$ (Theorem 4C).],
)

// ============================================================================
// SECTION 6: GENERAL TWO-MACHINE FLOW SHOP (THEOREM 5)
// ============================================================================

= General Two-Machine Flow Shop: What Fails and What Survives

*What fails.* Because reverse dominance is a special case of unrestricted positive durations, unrestricted two-machine instances immediately inherit Theorems 4A and 4B: arbitrary insertion-local minima have unbounded worst-case ratio $sup F slash F^* >= (n^2 - n + 1) slash (2 n - 1) ~ n slash 2$ (and $(F - F^*) slash F -> 1$), and Johnson best-insertion (uncapped or $n$-capped) violates $7 slash 5$ starting at $n = 6$ (ratio $1355 slash 939 approx 1.443$, approaching at least $2$ as $n -> infinity$). Moreover, unlike both dominant-machine regimes—where pair-exchange local optimality guarantees global optimality (Proposition 1 of the companion draft)—unrestricted instances defeat even the union of insertion and pair exchange (e.g., the six-job replication witnesses `0337` and `0557` in the draft, with exact combined barriers $+1$ and $+4$).

*What survives universally: exactness for $n <= 3$.* On the 2,384-instance grid in the companion draft, every 2-job and 3-job instance was solved exactly by Johnson best-insertion. We prove this is not an artifact of small integer grids, nor of dominance or tie-breaking: it is a universal theorem for all positive real durations.

#envbox("Theorem", "5", title: [Universal exactness of Johnson + best insertion for all $n <= 3$], color: teal, breakable: false)[
  For *every* unrestricted two-machine permutation flow-shop instance with $n <= 3$ and arbitrary positive real durations $a_j, b_j > 0$, starting from *any* valid Johnson order (partition $U = {j : a_j <= b_j}$ ordered by nondecreasing $a_j$, followed by $V = {j : a_j > b_j}$ ordered by nonincreasing $b_j$, with arbitrary tie-breaking within equal keys), best-improvement makespan-preserving insertion attains a global lexicographic optimum $(M^*, F^*)$ in *at most two accepted moves* (hence both uncapped and $n$-capped descent are exact). In particular, $n = 4$ is the universal minimum failure size.
]

#proof[
  For $n = 1$ there is one schedule; for $n = 2$ the two permutations are insertion neighbors, so $<= 1$ move suffices. Now let $n = 3$ and relabel the jobs so the starting Johnson order is $(1, 2, 3)$. Every permutation in $S_3$ except the exact reversal $(3, 2, 1)$ lies in $cal(N)_"ins" (1, 2, 3)$ (since $(3 - 1)^2 = 4$ of the $5$ other permutations are single-insertion neighbors). Consequently:
  - If some global optimum is $!= (3, 2, 1)$, then either $(1, 2, 3)$ is optimal ($0$ moves) or an optimum lies in $cal(N)_"ins" (1, 2, 3)$ ($1$ move).
  - If $(3, 2, 1)$ is the unique global optimum and $(1, 2, 3)$ is *not* an insertion-local minimum, step 1 moves to some strictly improving feasible $q in.not {(1,2,3), (3,2,1)}$; because $(3, 2, 1)$'s sole non-neighbor in $S_3$ is $(1, 2, 3)$, we have $(3, 2, 1) in cal(N)_"ins" (q)$, so step 2 reaches $(3, 2, 1)$ ($2$ moves—attained, for instance, at $a = (3, 2, 1), b = (1, 1, 1)$).

  It therefore suffices to prove that $(1, 2, 3)$ can *never* be a suboptimal insertion-local minimum with $(3, 2, 1)$ feasible and $F(3, 2, 1) < F(1, 2, 3)$. Suppose for contradiction that $M(3, 2, 1) = M(1, 2, 3) = M^*$, $F(3, 2, 1) < F(1, 2, 3)$, and every feasible $q in {(2,1,3), (1,3,2), (2,3,1), (3,1,2)}$ has $F(q) >= F(1, 2, 3)$.

  Put $S_a := a_1 + a_2 + a_3$ and $S_b := b_1 + b_2 + b_3$. For any permutation $(x, y, z)$, $M(x, y, z) = S_b + I_3 (x, y, z)$, where the three terms of the idle maximum are
  $ I_3 (x, y, z) = max(t_1, t_2, t_3) := max(a_x, space a_x + a_y - b_x, space S_a - S_b + b_z). $
  For every feasible permutation ($C_3 = M^*$), since $C_1 = a_x + b_x$ and $C_2 = max(a_x + b_x, a_x + a_y) + b_y = a_x + max(b_x, a_y) + b_y$, we have
  $ F(x, y, z) - M^* = C_1 + C_2 = 2 a_x + b_x + b_y + max(b_x, a_y). $
  Because $(1, 2, 3)$ respects Johnson's partition $U = {a <= b}$ before $V = {a > b}$, there are exactly four cases:

  *Case 1: `UUU` ($a_i <= b_i$ for all $i$, and $a_1 <= a_2 <= a_3$).*
  In $(3, 2, 1)$, $t_2(321) = a_3 + (a_2 - b_3) <= a_3$ and $t_3(321) = a_3 + (a_2 - b_3) + (a_1 - b_2) <= a_3$ (as $a_1 <= a_2 <= a_3 <= b_3$ and $a_1 <= a_2 <= b_2$), so $I_3 (321) = a_3$. Since $b_3 >= a_3 >= a_2$, $C_1 + C_2(321) = 2 a_3 + 2 b_3 + b_2$. If $b_1 <= a_2$, then
  $ C_1 + C_2(123) = 2 a_1 + b_1 + b_2 + a_2 <= 4 a_3 + b_2 <= 2 a_3 + 2 b_3 + b_2 = C_1 + C_2(321), $
  contradicting $F(321) < F(123)$. Thus $b_1 > a_2 >= a_1$, giving $a_1 - b_1 < 0$ strictly. Consequently $t_2(123) = a_1 + (a_2 - b_1) < a_1 <= a_3$ and $t_3(123) = a_3 + (a_1 - b_1) + (a_2 - b_2) < a_3$. Equality $I_3 (123) = I_3 (321) = a_3$ therefore forces $t_1(123) = a_1 = a_3$, so $a_1 = a_2 = a_3 =: a <= b_i$ for all $i$. Every permutation then has $I_3 = a$ (all $6$ feasible) and $C_1 + C_2(x, y, z) = 2 a + 2 b_x + b_y$. Local optimality at $(1, 2, 3)$ against $(2, 1, 3)$ and $(1, 3, 2)$ yields $b_2 >= b_1$ and $b_3 >= b_2$, contradicting $F(321) < F(123) <==> b_3 < b_1$.

  *Case 2: `VVV` ($a_i > b_i$ for all $i$, and $b_1 >= b_2 >= b_3$).*
  In $(3, 2, 1)$, $t_3(321) - t_2(321) = a_1 - b_2 > b_1 - b_2 >= 0$ and $t_3(321) - t_1(321) = (a_1 - b_2) + (a_2 - b_3) > 0$, so $I_3 (321) = S_a - S_b + b_1$. In $(1, 2, 3)$, $t_1(123) = I_3 (321) - (a_2 - b_2) - (a_3 - b_3) < I_3 (321)$, $t_2(123) = I_3 (321) - (a_3 - b_3) - (b_1 - b_2) < I_3 (321)$, and $t_3(123) = S_a - S_b + b_3 <= I_3 (321)$. Hence $I_3 (123) = I_3 (321)$ forces $b_1 = b_2 = b_3 =: b < a_i$ for all $i$. Every permutation is then feasible with $C_1 + C_2(x, y, z) = 2 a_x + a_y + 2 b$. Local optimality against $(2, 1, 3)$ and $(1, 3, 2)$ gives $a_2 >= a_1$ and $a_3 >= a_2$, contradicting $F(321) < F(123) <==> a_3 < a_1$.

  *Case 3: `UUV` ($a_1 <= b_1$, $a_2 <= b_2$, $a_1 <= a_2$, and $a_3 > b_3$).*
  Compare each term of $I_3 (123)$ against $I_3 (321)$:
  $ t_1(123) = a_1 <= a_2 < a_2 + (a_3 - b_3) = t_2(321) <= I_3 (321), $
  $ t_2(123) = a_2 + (a_1 - b_1) <= a_2 < t_2(321) <= I_3 (321), $
  $ t_3(123) = a_3 + (a_1 - b_1) + (a_2 - b_2) <= a_3 = t_1(321) <= I_3 (321). $
  Equality $I_3 (123) = I_3 (321)$ forces $a_1 = b_1$, $a_2 = b_2$, and $t_2(321) <= a_3 <==> a_2 <= b_3$, so $a_1 = b_1 <= a_2 = b_2 <= b_3 < a_3$. Then $C_1 + C_2(123) = 3 a_1 + 2 a_2 <= 5 a_2 < 2 a_3 + 2 b_3 + a_2 = C_1 + C_2(321)$, contradicting $F(321) < F(123)$.

  *Case 4: `UVV` ($a_1 <= b_1$, $a_2 > b_2$, $a_3 > b_3$, and $b_2 >= b_3$).*
  Compare each term of $I_3 (123)$ against $I_3 (321)$:
  $ t_1(123) = a_1 < a_1 + (a_2 - b_2) + (a_3 - b_3) = t_3(321) <= I_3 (321), $
  $ t_2(123) = a_2 + (a_1 - b_1) <= a_2 < a_2 + (a_3 - b_3) = t_2(321) <= I_3 (321), $
  $ t_3(123) = (a_2 + a_3 - b_3) + (a_1 - b_1) + (b_3 - b_2) <= a_2 + a_3 - b_3 = t_2(321) <= I_3 (321). $
  Equality $I_3 (123) = I_3 (321)$ forces $a_1 = b_1$, $b_2 = b_3$, and $t_3(321) <= t_2(321) <==> a_1 <= b_2$, so $a_1 = b_1 <= b_2 = b_3 < a_2, a_3$. Then $C_1 + C_2(123) = 3 a_1 + b_2 + a_2 <= 4 b_2 + a_2 < 2 a_3 + 2 b_2 + a_2 = C_1 + C_2(321)$, contradicting $F(321) < F(123)$.
]

// ============================================================================
// SECTION 7: RELATION TO PRIOR WORK & PRIORITY DISCLAIMER
// ============================================================================

= Relation to Prior Work and Priority Disclaimer

The exact dominant-machine cost decompositions, optimal endpoint tie rules, neighborhood connectivity, and an earlier five-job strict insertion trap all predate both the companion draft and the present note:

- *Optimal dominant-machine endpoint rules.* Gupta, Neppalli & Werner (2001, §4, Case 2, *Theorem 10*, eqs. 17–21) derived the first-machine-dominant formulas ($min a >= max b$) and proved the optimal last-job tie rule (minimum $b_j$, breaking ties by *maximum $a_j$*, remaining jobs in nondecreasing $a_j$). T'Kindt, Gupta & Billaut (ORP3 2001, §II, *Theorems 2–3*, p. 2; journal expansion 2003) state both dominant-machine rules, including the reverse-dominance rule ($max a <= min b$: minimum $a_j$ with *minimum $b_j$* first, suffix sorted by $b_j$). Xiang, Tang & Cheng (2000) independently decomposed completion times under general dominating machines.
- *Single-machine deadline equivalence.* Under $min a >= max b$, setting processing times $p_j = a_j$ and deadlines $D_j = M^* - b_j = sum_i a_i + b_min - b_j$ yields an exact bijection of feasible permutations, moves, and cost differences with $1 bar.v overline(d)_j bar.v sum C_j$. The optimal backward endpoint rule is therefore an elementary special case of Smith (1956, §V) and Hoogeveen & van de Velde (1995, §2, Algorithm I).
- *Makespan-preserving shift and pairwise-interchange local search.* Gupta & Werner (1999) and Gupta, Hennig & Werner (2002, §2, *Theorem 1* and §8) studied best-improvement makespan-preserving shift (insertion) and pairwise-interchange neighborhoods, proved connectivity of the minimum-makespan subgraph via adjacent interchanges, and empirically reported advantages of pairwise interchanges over shifts. Connectivity permits temporary cost increases and yields no locality ratio or minimax barrier.
- *Earlier five-job strict insertion trap.* Abdul-Razaq & Motair (2018, *Example 4.1*, physical PDF p. 6; attributing the input times to Rajendran 1992) publish $a = (15, 5, 16, 5, 7)$, $b = (19, 10, 12, 20, 12)$ with schedule #ord("25431") at $(78, 226)$ and optimal #ord("25134") at $(78, 224)$. Independent enumeration confirms that #ord("25431") is a strict insertion-local minimum with exact escape rise $6$ (via #ord("25143")) and a one-swap optimum, while *both* Johnson tie orders #ord("24513") and #ord("42513") reach #ord("25134") in one best insertion, bypassing the trap.
- *Minimax depth and scheduling locality gaps.* The minimax temporary rise parallels Hajek's depth (1988, §1). Worst-case locality-gap bounds for jump/shift local search in scheduling have been studied primarily for parallel-machine makespan and total completion time (e.g., Schuurman & Vredeveld 2007).

#remark(title: "Historical priority and search-scope disclaimer")[
  Targeted open-web searches across bicriteria two-machine flow shops, makespan-preserving shift/insertion search, and single-machine deadline scheduling ($1 bar.v overline(d)_j bar.v sum C_j$) did not locate a published statement of the exact $7 slash 5$ ($2 slash 7$) first-machine-dominant locality bound, the $(n^2 - n + 1) slash (2 n - 1)$ reverse-dominance bound, the $n$-move cap witnesses, or Theorem 5. However, open-web searching is bounded—paywalled articles (including Rajendran 1992, Gupta, Palanimuthu & Chen 1999, Gupta & Werner 1999, and the full publisher text of T'Kindt, Gupta & Billaut 2003), theses, and unindexed technical reports were not exhaustively inspected. A distinct construction or proof does *not* establish historical priority, and no claim of historical priority is made.
]

// ============================================================================
// SECTION 8: INDEPENDENT VERIFICATION AND OPEN PROBLEMS
// ============================================================================

= Independent Exact Verification and Open Problems

== Reproducible Exact-Arithmetic Verification

All claims, algebraic identities, edge cases, parametric families, and numerical witnesses in this paper are independently verified by the standalone zero-dependency Python 3.10+ script `verify_bounds.py` included in this repository. Run from the repository root (without `-O` so assertions remain active):
#block(
  width: 100%,
  inset: (x: 9pt, y: 5.5pt),
  fill: tint,
  stroke: 0.4pt + border,
  radius: 3pt,
)[`python3 verify_bounds.py`]
The verifier computes every schedule cost by two independent exact recurrences (direct completion recurrence and cumulative idle-time formulation) in arbitrary-precision integer and `fractions.Fraction` arithmetic, checks exact optima via independent subset Pareto-frontier dynamic programming and exhaustive permutation enumeration (for small $n$), evaluates layer-cake integrals exactly over piecewise-constant intervals, and writes all audited outputs to `verification_results.json`:

#figure(
  table(
    columns: (1.50fr, 2.35fr, 1.65fr),
    align: (left, left, left),
    [Result Audited], [Exact Verification Scope], [Verified Outcome],
    [Lemma 1 & Theorem 1 (FMD)],
    [$9$ hand-crafted boundary/tie/rational edge cases (exhaustively over all $n!$ orders) $+$ 3,113 local minima ($n in {3..12}$)],
    [$0$ characterization or identity discrepancies; max random $F slash F^* = 6007 slash 4415 approx 1.3606 < 7 slash 5$],
    [Theorem 1 sharp families],
    [$n = 3$ local-min family ($s <= 10^4$); $n = 4$ family $a = t + (2 s, s, 0, 1)$; padded 1-move Johnson family ($n in {4..50}, s = 10^5$)],
    [All $1$-move strict traps verified ($n = 4$: $70038 slash 50040 approx 1.39964$; $n = 10$: $700845 slash 500847 approx 1.39932$)],
    [Theorem 2 (4-param Prop. 2)],
    [$7$ integer & rational settings covering $m = h$, case `0648`, $d = 5$, $s = 10$, barrier/gap $in [0, 15 slash 4]$],
    [All $7$ neighbors of `1324`, $5$ of `3214`, gap $2 h$, all-paths rise $m - h$, tie reversal & monotone path match],
    [Theorem 3 ($n$-move cap)],
    [$n = 8$ ($9$ moves) & $n = 15$, $|E|=1$ ($16$ moves); exact uncapped vs. $n$-capped traces],
    [$n = 8$ stops at $1824 > 1823 = F^*$; $n = 15$ stops at 1,528,981 $>$ 1,528,967 $= F^*$],
    [Theorems 4A, 4B, 4C (RMD)],
    [$949$ RMD local-min identities ($n = 2..10$); tightness up to $n = 20$; 6-job witness & 2-move family up to $n = 43$; $|E_1| = 2$ check],
    [$0$ identity discrepancies; $n=20$ trap $9.7653 < 127 slash 13$; $n=6$ witness $1355 slash 939 approx 1.4430 > 7 slash 5$; all $|E_1|=2$ runs $< 3$],
    [Theorem 5 (general $n <= 3$)],
    [Exhaustive ${1, dots, 6}^6$ (46,656 instances) $+$ 10,500 valid Johnson starts across 10,000 wide-range random instances],
    [$0$ misses; max accepted moves $= 2$],
    [Abdul-Razaq & Motair (2018)],
    [Full $5! = 120$ enumeration of Example 4.1 ($34$ feasible orders)],
    [$M^* = 78, F^* = 224$, strict trap `25431` ($226$), rise $6$, both Johnson starts optimal in $1$ move],
  ),
  caption: [Summary of exact-arithmetic checks executed by `verify_bounds.py` (`ALL VERIFICATION CHECKS PASSED`).],
)

== Machine-Checked Lean 4 Formalization

In addition to the exact-arithmetic Python verifier, the repository includes a self-contained, zero-dependency **Lean 4** (`v4.20.0`, no Mathlib) formalization in `lean/` that machine-checks the core analytical theorems over an arbitrary linearly ordered commutative ring `R` (covering $RR$, $QQ$, $ZZ$, and every ordered field) and verifies the concrete witnesses by pure kernel reduction (`rfl` / `decide`). Build and audit locally via:
#block(
  width: 100%,
  inset: (x: 9pt, y: 5.5pt),
  fill: tint,
  stroke: 0.4pt + border,
  radius: 3pt,
)[`cd lean && lake build && lake env lean VerifyAxioms.lean`]
All modules compile with zero errors, zero warnings, zero `sorry`s, zero custom axioms, and zero `native_decide`:

#figure(
  table(
    columns: (1.20fr, 1.85fr, 1.50fr, 0.95fr),
    align: (left, left, left, left),
    [Paper Result], [Lean 4 Theorem(s)], [Module], [Kernel Axioms],
    [Theorem 1 (FMD)],
    [`theorem1_fmd_bound`, `theorem1_fmd_strict` ($5 F < 7 F^*$ for all $n >= 1$)],
    [`FlowshopBounds/FMD.lean`],
    [Standard 3],
    [Theorem 2 (Prop. 2)],
    [`theorem2_exact_gap`, `theorem2_exit_offset`, `theorem2_transition_barrier`, `theorem2_3214_localMin`],
    [`FlowshopBounds/Prop2.lean`],
    [Standard 3],
    [Theorem 3 ($n$-cap)],
    [`witness8_*` ($9$ moves), `witness15_*` ($|E| = 1$, $16$ moves)],
    [`FlowshopBounds/CapWitness.lean`],
    [None ($0$)],
    [Theorem 4A (RMD)],
    [`theorem4A_rmd_bound` ($n >= 2$), `theorem4A_rmd_strict` ($n >= 3$)],
    [`FlowshopBounds/RMD.lean`],
    [Standard 3],
    [Theorem 4B (RMD $n = 6$)],
    [`rmd6_is_rmd`, `rmd6_johnson_2_moves_trap`, `rmd6_opt_score`, `rmd6_refutes_seven_fifths`],
    [`FlowshopBounds/CapWitness.lean`],
    [None ($0$)],
    [Theorem 5 ($n = 3$)],
    [`theorem5_general_n3_exact` (all four cases `UUU`, `VVV`, `UUV`, `UVV`)],
    [`FlowshopBounds/GeneralN3.lean`],
    [Standard 3],
  ),
  caption: [Machine-checked Lean 4 formalization (`Standard 3` denotes Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`; `None (0)` denotes pure kernel reduction). Note that formalization surfaced the exact boundary distinction in Theorem 4A: at $n = 2$, $(n^2 - n + 1) slash (2 n - 1) = 1$ holds with equality, while strict inequality holds for all $n >= 3$.],
)

== Open Problems

1. *Worst-case ratio and step complexity of $n$-capped FMD descent.* Theorem 3 proves that $n$-capped Johnson best-insertion in FMD can halt strictly before reaching a local minimum, even when $|E| = 1$. Does $F(pi^((n))) slash F^* < 7 slash 5$ still hold for every $n$-capped FMD trajectory, or can an adversarial trajectory remain above $7 slash 5$ after $n$ accepted moves? More generally, what is the asymptotic growth of the worst-case number of accepted moves $T_max (n)$ for best-improvement single insertion in FMD (and in pure weighted sorting of $sum (n - k + 1) a_(pi_k)$)?
2. *Exact Johnson-reachable supremum in RMD.* Theorems 4B and 4C bracket the Johnson-reachable RMD supremum between $2$ and $3$ when $|E_1| = 2$. Is the true supremum over all RMD instances (including $|E_1| >= 3$) equal to $2$, strictly between $2$ and $3$, or unbounded in $n$ when $|E_1| >= 3$?
3. *Exact local-optimum and Johnson-descent ratios in unrestricted two-machine flow shops.* In numerical searches at $n in {3, 4, 5\}$, no unrestricted insertion-local minimum exceeded the RMD supremum $(n^2 - n + 1) slash (2 n - 1)$. Does $(n^2 - n + 1) slash (2 n - 1)$ remain the exact upper bound across *all* unrestricted $n$-job insertion-local minima, or can non-dominant machine interactions exceed it (or push unrestricted Johnson descent above $2$)?
4. *General single-machine deadlines ($1 bar.v overline(d)_j bar.v sum C_j$).* First-machine dominance corresponds to $1 bar.v overline(d)_j bar.v sum C_j$ with only two effective deadline tiers. How does the insertion locality ratio behave when jobs carry arbitrary individual deadlines?

// ============================================================================
// REFERENCES
// ============================================================================

= References

#set par(hanging-indent: 1.5em, first-line-indent: 0pt, leading: 0.54em, spacing: 0.42em)
#set text(size: 8.9pt)

[1] Abdul-Razaq, T. S., & Motair, H. M. (2018). On the two machine permutation flowshop scheduling problems using variable neighborhood search algorithms. _Muthanna Journal of Pure Science_, 5(1), 36–47. `doi:10.52113/2/05.01.2018/36-47` (Example 4.1, physical PDF p. 6).

[2] Gupta, J. N. D., Hennig, K., & Werner, F. (2002). Local search heuristics for two-stage flow shop problems with secondary criterion. _Computers & Operations Research_, 29(2), 123–149. `doi:10.1016/S0305-0548(00)00061-7` (§2, Theorem 1; §8).

[3] Gupta, J. N. D., Neppalli, V. R., & Werner, F. (2001). Minimizing total flow time in a two-machine flowshop problem with minimum makespan. _International Journal of Production Economics_, 69(3), 323–338. `doi:10.1016/S0925-5273(00)00039-6` (author manuscript §4, Case 2, Theorem 10, eqs. 17–21).

[4] Gupta, J. N. D., Palanimuthu, N., & Chen, C.-L. (1999). Designing a tabu search algorithm for the two-stage flow shop problem with secondary criterion. _Production Planning & Control_, 10(3), 251–265. `doi:10.1080/095372899233217`.

[5] Gupta, J. N. D., & Werner, F. (1999). On the solution of 2-machine flow and open shop scheduling problems with secondary criteria. _15th ISPE/IEE International Conference on CAD/CAM, Robotics, and Factories of the Future_, MW4.1–MW4.6.

[6] Hajek, B. (1988). Cooling schedules for optimal annealing. _Mathematics of Operations Research_, 13(2), 311–329. `doi:10.1287/moor.13.2.311` (§1, p. 313).

[7] Hoogeveen, J. A., & van de Velde, S. L. (1995). Minimizing total completion time and maximum cost simultaneously is solvable in polynomial time. _Operations Research Letters_, 17(5), 205–208. `doi:10.1016/0167-6377(95)00023-D` (§2, Algorithm I, Theorem 1).

[8] Johnson, S. M. (1954). Optimal two- and three-stage production schedules with setup times included. _Naval Research Logistics Quarterly_, 1(1), 61–68. `doi:10.1002/nav.3800010110`.

[9] Rajendran, C. (1992). Two-stage flowshop scheduling problem with bicriteria. _Journal of the Operational Research Society_, 43(9), 871–884. `doi:10.1057/jors.1992.126`.

[10] Schuurman, P., & Vredeveld, T. (2007). Performance guarantees of local search for multiprocessor scheduling. _INFORMS Journal on Computing_, 19(1), 52–63. `doi:10.1287/ijoc.1050.0151`.

[11] Smith, W. E. (1956). Various optimizers for single-stage production. _Naval Research Logistics Quarterly_, 3(1–2), 59–66. `doi:10.1002/nav.3800030106` (§V, pp. 63–64).

[12] T'Kindt, V., Gupta, J. N. D., & Billaut, J.-C. (2001). A branch-and-bound algorithm to solve a two-machine bicriteria flowshop scheduling problem. _Proceedings of ORP3_, Paris, 26–29 September 2001 (§II, Theorems 2–3, p. 2).

[13] T'Kindt, V., Gupta, J. N. D., & Billaut, J.-C. (2003). Two-machine flowshop scheduling with a secondary criterion. _Computers & Operations Research_, 30(4), 505–526. `doi:10.1016/S0305-0548(02)00021-7`.

[14] Xiang, S., Tang, G., & Cheng, T. C. E. (2000). Solvable cases of permutation flowshop scheduling with dominating machines. _International Journal of Production Economics_, 66(1), 53–57. `doi:10.1016/S0925-5273(99)00106-1`.
