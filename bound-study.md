# Tight Worst-Case Bounds for Makespan-Preserving Insertion Search in Two-Machine Flow Shops

## Summary

We investigate the worst-case suboptimality of makespan-preserving single-insertion local search for the two-machine lexicographic permutation flow-shop problem $F2 \mid\mid \mathrm{Lex}(C_{\max}, \sum C_j)$, generalizing the one-parameter four-job counterexample family (Proposition 2 of the companion computational study) and separating three distinct objects that must not be conflated: (i) **any makespan-preserving insertion-local minimum**, (ii) **uncapped Johnson best-insertion descent to convergence**, and (iii) **the $n$-move-capped implementation**.

| Regime | Any insertion-local minimum | Uncapped Johnson best-insertion | $n$-capped Johnson best-insertion |
|---|---|---|---|
| **First-machine dominant** ($\min_j a_j \ge \max_j b_j$), $n \le 2$ | Exact ($F/F^\star = 1$) | Exact ($\le 1$ move) | Exact ($\le 1$ move) |
| **First-machine dominant**, $n = 3$ | Tight strict bound $F/F^\star < 7/5$, $(F-F^\star)/F < 2/7$ (supremum $7/5$) | **Exact** ($F/F^\star = 1$, $\le 2$ moves) | **Exact** ($\le 2$ moves) |
| **First-machine dominant**, $n \ge 4$ | Tight strict bound **$F/F^\star < 7/5$**, **$(F-F^\star)/F < 2/7$** (supremum $7/5$) | Tight strict bound **$F/F^\star < 7/5$** (supremum $7/5$ reached in $1$ move for every $n \ge 4$) | **Cap can stop before a local minimum** (verified at $n=8$ in $9$ moves, and at $n=15$ with unique eligible endpoint in $16$ moves); worst-case capped ratio open |
| **Second-machine dominant** ($\min_j b_j \ge \max_j a_j$), $n \ge 2$ | Tight strict bound **$F/F^\star < \dfrac{n^2 - n + 1}{2n - 1} \sim \dfrac{n}{2}$**, $\dfrac{F-F^\star}{F} < \dfrac{(n-1)(n-2)}{n^2-n+1} \to 1$ (**$7/5$ fails for $n \ge 4$**) | **$7/5$ fails for $n \ge 6$**: explicit $2$-move family approaches $\dfrac{2n-3}{n} \to 2$ (witness $1355/939 \approx 1.443$ at $n=6$); when $\lvert E_1 \rvert = 2$, proved **$F/F^\star < 3$** | **$7/5$ fails for $n \ge 6$** (same $2$-move witness); cap can also stop early |
| **Unrestricted** ($a_j, b_j > 0$), $n \le 3$ | Can approach $7/5$ at $n=3$ (via FMD/RMD) | **Exact for all $n \le 3$** (any valid Johnson tie-break, $\le 2$ moves) | **Exact for all $n \le 3$** ($\le 2$ moves) |
| **Unrestricted**, $n \ge 4$ | Unbounded: $\sup F/F^\star \ge \dfrac{n^2-n+1}{2n-1} \sim \dfrac{n}{2}$ | **$7/5$ fails for $n \ge 6$** ($\sup \ge 2$); pair exchange also fails at $n=6$ | **$7/5$ fails for $n \ge 6$** |

**Key findings:**
1. **Sharp first-machine-dominant bound (Theorem 1).** Under $\min_j a_j \ge \max_j b_j$, for every $n \ge 1$ and arbitrary positive real durations $a_j, b_j > 0$, every makespan-preserving insertion-local minimum $\pi$ satisfies an exact five-term layer-cake identity for $7F^\star - 5F(\pi) = 2F(\pi) - 7(F(\pi) - F^\star)$, yielding the **strict** inequality
   $$\frac{F(\pi) - F^\star}{F(\pi)} < \frac{2}{7} \quad \Longleftrightarrow \quad \frac{F(\pi)}{F^\star} < \frac{7}{5} \quad \Longleftrightarrow \quad \frac{F(\pi) - F^\star}{F^\star} < \frac{2}{5},$$
   with explicit positive slack $7F^\star - 5F(\pi) \ge 2\sum_j b_j + n(n+1)\min_j a_j > 0$. Equality is never attained (even if zero durations with $F^\star > 0$ are permitted). The supremum $2/7$ ($7/5$) is approached by strict local minima for every $n \ge 3$ and by **1-move Johnson best-insertion descent** (hence both uncapped and $n$-capped) for every $n \ge 4$.
2. **Four-parameter generalization of Proposition 2 (Theorem 2).** For $0 < b_2 = b_4 < b_3 < b_1 \le z < c < x < y$ with $g = c - z$, $h = x - c$, and $m = y - x \ge h$, Johnson's order `1324` moves uniquely to `3214` and stops (strictly when $m > h$), with exact gap $2h$, unique optimum `3412` via one swap, and exact makespan-preserving insertion-only escape rise (and Hajek depth) $m - h$ across all feasible paths. Thus gap $2h$ and escape rise $m - h$ vary independently over all positive reals: the barrier-to-gap ratio spans $(0, \infty)$, specializing both to the draft's Proposition 2 ($g = h = d, m = 2d$; limit $2/15$) and to the sharp family $a = t + (2s, s, 0, 1)$ ($g = 1, h = s - 1, m = s$; limit $2/7$).
3. **Move-cap separation (Theorem 3).** In first-machine dominance, greedy best-insertion from Johnson's order does **not** always converge within $n$ accepted moves. An explicit $8$-job witness ($\max a = 211$) requires $9$ accepted moves, stopping strictly suboptimal at step $8$; an explicit $15$-job witness with a **unique** eligible last job ($|E|=1$, where every true local minimum is globally optimal) requires $16$ accepted moves. Theorem 1 therefore does not transfer silently to the $n$-capped implementation.
4. **Reverse-dominance refutation and exact $n$-dependent law (Theorem 4).** Under $\min_j b_j \ge \max_j a_j$, the $7/5$ bound fails sharply. A dual five-term layer-cake identity proves the tight strict local-optimum bound $F(\pi)/F^\star < (n^2 - n + 1)/(2n - 1) \sim n/2$ for every $n \ge 2$, approached by strict local minima for every $n \ge 3$. Even from Johnson's order, an explicit 2-move positive-integer family reaches strict local minima with $F(\pi)/F^\star \to (2n - 3)/n \to 2$ for every $n \ge 6$ (already $1355/939 \approx 1.443 > 7/5$ at $n = 6$), refuting $7/5$ for both uncapped and $n$-capped descent. Conversely, when $|E_1| = 2$, uncapped Johnson best-insertion is proved to satisfy $F(\pi)/F^\star < 3$, compressing an unbounded $\Theta(n)$ local-minimum ratio to a constant in $[2, 3)$.
5. **Universal 3-job exactness in unrestricted two-machine flow shops (Theorem 5).** While general instances inherit all reverse-dominance refutations for $n \ge 4$ (and also defeat pair exchange at $n = 6$), for **every** unrestricted instance with $n \le 3$ and positive real durations $a_j, b_j > 0$, best-improvement makespan-preserving insertion from **any** valid Johnson order reaches a global lexicographic optimum $(M^\star, F^\star)$ in **at most two moves**. Thus $n = 4$ is the universal minimum failure size.

All theorems, identities, parametric families, edge cases, and witnesses are independently verified in exact integer and rational arithmetic by [verify_bounds.py](verify_bounds.py) with archived output in [verification_results.json](verification_results.json).

---

## 0. Model, Conventions, and the Three Objects

Let $n \ge 1$ jobs $\{1, \dots, n\}$ be available at time $0$ with positive real durations $a_j, b_j > 0$ on machines $1$ and $2$, respectively. Both machines process the jobs in the same permutation $\pi = (\pi_1, \dots, \pi_n)$, with unlimited intermediate buffer, no setup times, and no preemption. Starting each operation as early as possible yields the recurrences $A_0 = C_0 = 0$ and
$$A_k(\pi) = A_{k-1}(\pi) + a_{\pi_k}, \qquad C_k(\pi) = \max\big(A_k(\pi), C_{k-1}(\pi)\big) + b_{\pi_k} \quad (1 \le k \le n).$$
The makespan is $M(\pi) = C_n(\pi)$ and the total machine-2 completion time is $F(\pi) = \sum_{k=1}^n C_k(\pi)$. Writing $B_k(\pi) = \sum_{h=1}^k b_{\pi_h}$ (with $B_0 = 0$) and $I_k(\pi) = C_k(\pi) - B_k(\pi)$, induction gives $I_k(\pi) = \max_{1 \le h \le k}(A_h(\pi) - B_{h-1}(\pi))$, so
$$M(\pi) = B_n + I_n(\pi), \qquad F(\pi) = \sum_{k=1}^n (n - k + 1) b_{\pi_k} + \sum_{k=1}^n I_k(\pi).$$
We minimize $(M(\pi), F(\pi))$ lexicographically: let $M^\star = \min_\pi M(\pi)$, call $\pi$ **feasible** if $M(\pi) = M^\star$, and define $F^\star = \min_{\pi : M(\pi) = M^\star} F(\pi)$.

**Johnson initialization.** Partition jobs into $U = \{j : a_j \le b_j\}$ and $V = \{j : a_j > b_j\}$. Order $U$ by nondecreasing $a_j$, followed by $V$ by nonincreasing $b_j$; break ties within equal keys by increasing job label unless explicitly stated otherwise. By Johnson's theorem (1954), every such order attains $M^\star$.

**Makespan-preserving insertion neighborhood.** From $\pi$, a single insertion removes $\pi_i$ from position $i \in \{1, \dots, n\}$ and reinserts it at position $j \in \{1, \dots, n\} \setminus \{i\}$. Omitting the redundant adjacent-swap descriptions $j = i - 1$ yields the $(n-1)^2$ distinct neighbors $\mathcal{N}_{\mathrm{ins}}(\pi)$ in deterministic `(leftmost source i, leftmost destination j)` order. A neighbor $\pi' \in \mathcal{N}_{\mathrm{ins}}(\pi)$ is **feasible** if $M(\pi') = M^\star$.

**Three distinct algorithmic objects.** Throughout this note we separate:
1. **Any insertion-local minimum:** any feasible $\pi$ such that $F(\pi') \ge F(\pi)$ for all feasible $\pi' \in \mathcal{N}_{\mathrm{ins}}(\pi)$ (**strict** if $F(\pi') > F(\pi)$ for all feasible $\pi' \in \mathcal{N}_{\mathrm{ins}}(\pi)$).
2. **Uncapped Johnson best-insertion descent:** start at Johnson's order $\pi^{(0)}$ and repeatedly move to the feasible $\pi' \in \mathcal{N}_{\mathrm{ins}}(\pi^{(t)})$ minimizing $F(\pi')$ subject to $F(\pi') < F(\pi^{(t)})$ (tie-breaking by earliest `(i, j)` in $\mathcal{N}_{\mathrm{ins}}$), terminating when no strictly improving feasible insertion exists (guaranteed finite since $F$ strictly decreases over finitely many permutations).
3. **$n$-capped Johnson best-insertion descent:** the same deterministic descent halted as soon as either no strictly improving feasible insertion exists **or** $n$ moves have been accepted.

**Escape rise and Hajek depth.** On the graph $G_{\mathrm{ins}}$ whose vertices are all feasible permutations and whose edges join insertion neighbors, the **insertion-only minimax escape rise** from a feasible order $p$ to the global-optimum set $\Omega^\star = \{q : M(q) = M^\star, F(q) = F^\star\}$ is
$$H_{\mathrm{ins}}(p) = \min_{\gamma \in \mathcal{P}(p, \Omega^\star)} \max_{q \in \gamma} \big(F(q) - F(p)\big),$$
where $\mathcal{P}(p, \Omega^\star)$ is the set of all paths in $G_{\mathrm{ins}}$ from $p$ to $\Omega^\star$. By contrast, Hajek's depth (1988, §1, p. 313) replaces $\Omega^\star$ by $\{q : M(q) = M^\star, F(q) < F(p)\}$, so depth $\le H_{\mathrm{ins}}(p)$ in general.

**Normalization conventions.** Relative to the local solution $F$ versus relative to the optimum $F^\star$:
$$r = \frac{F}{F^\star} \iff \frac{F - F^\star}{F} = 1 - \frac{1}{r} \iff \frac{F - F^\star}{F^\star} = r - 1.$$
In particular, $r = 7/5$ corresponds to savings fraction $(F - F^\star)/F = 2/7$ and excess over optimum $(F - F^\star)/F^\star = 2/5$.

---

## 1. First-Machine-Dominant Class ($\min_j a_j \ge \max_j b_j$): Sharp $2/7$ ($7/5$) Bound

### 1.1 Cost Structure, Eligibility, and Endpoint Rule

Assume $\min_j a_j \ge \max_j b_j$ with all $a_j, b_j > 0$. By induction on $k$, $C_1(\pi) = a_{\pi_1} + b_{\pi_1} = A_1(\pi) + b_{\pi_1}$, and if $C_{k-1}(\pi) = A_{k-1}(\pi) + b_{\pi_{k-1}}$, then
$$A_k(\pi) = A_{k-1}(\pi) + a_{\pi_k} \ge A_{k-1}(\pi) + b_{\pi_{k-1}} = C_{k-1}(\pi),$$
so $C_k(\pi) = A_k(\pi) + b_{\pi_k}$ for every $k \in \{1, \dots, n\}$. Summing over $k$ gives the exact identities of Gupta, Neppalli & Werner (2001, §4, Case 2, Theorem 10, eqs. 17–21) and T'Kindt, Gupta & Billaut (ORP3 2001, Theorem 2):
$$M(\pi) = \sum_{j=1}^n a_j + b_{\pi_n}, \qquad F(\pi) = \sum_{k=1}^n (n - k + 1) a_{\pi_k} + \sum_{j=1}^n b_j.$$
Let $b_{\min} := \min_j b_j$, $E := \{j \in \{1, \dots, n\} : b_j = b_{\min}\}$ (the nonempty set of **eligible last jobs**), and $A := \max_{j \in E} a_j$. A permutation $\pi$ is feasible iff $\pi_n \in E$. By the rearrangement inequality on the prefix weights $(n, n-1, \dots, 2)$ and the choice of last job weight $1$, $F(\pi) = F^\star$ iff $\pi_n \in E$ has $a_{\pi_n} = A$ and the prefix satisfies $a_{\pi_1} \le a_{\pi_2} \le \dots \le a_{\pi_{n-1}}$ (Gupta, Neppalli & Werner 2001, Thm. 10).

**Boundary check ($\min a = \max b$) for Johnson's order.** If $b_{\min} < \max_j b_j$, then every $j \in E$ satisfies $a_j \ge \min a \ge \max b > b_{\min} = b_j$, so $E \subseteq V = \{a > b\}$ and $E$ forms the final block of Johnson's order, putting the largest-label job of $E$ last. If $b_{\min} = \max_j b_j$, then $b_j$ is constant and $E = \{1, \dots, n\}$, so every permutation (including Johnson's) ends in $E$. Thus Johnson's order is always feasible even on the boundary $\min a = \max b$.

### 1.2 Complete Characterization of Insertion-Local Minima

**Lemma 1 (Exact characterization with arbitrary ties and degeneracies).**
*Assume $\min_j a_j \ge \max_j b_j$ and let $\pi$ be feasible ($\pi_n \in E$) with $B := a_{\pi_n} \le A := \max_{j \in E} a_j$. Define*
$$\Delta_{\mathrm{ins}}(\pi) := \sum_{i=1}^n (a_i - A)_+ - (A - B),$$
*where $x_+ := \max(x, 0)$.*
1. *$\pi$ is a makespan-preserving insertion-local minimum if and only if*
   $$a_{\pi_1} \le a_{\pi_2} \le \dots \le a_{\pi_{n-1}} \qquad \text{and} \qquad \big(A = B \;\text{ or }\; \Delta_{\mathrm{ins}}(\pi) \ge 0\big).$$
   *(When $A = B$, $\pi$ is globally optimal and $\Delta_{\mathrm{ins}}(\pi) = \sum_{i=1}^n (a_i - A)_+ \ge 0$ automatically, so the second condition can be written uniformly as $\Delta_{\mathrm{ins}}(\pi) \ge 0$.)*
2. *When $A > B$, $\pi$ is a **strict** insertion-local minimum if and only if $a_{\pi_1} < a_{\pi_2} < \dots < a_{\pi_{n-1}}$ and $\Delta_{\mathrm{ins}}(\pi) > 0$.*
3. *When $A = B$ (global optimum), $\pi$ is a **strict** insertion-local minimum if and only if $a_{\pi_1} < a_{\pi_2} < \dots < a_{\pi_{n-1}}$ and it is not the case that both $\pi_{n-1} \in E$ and $a_{\pi_{n-1}} = B$. (Note that when $a_{\pi_{n-1}} > B$ and another job $j \in E \setminus \{\pi_n\}$ also has $a_j = B$, $\pi$ is a strict insertion-local minimum even though exchanging $j$ with $\pi_n$ produces another global optimum of equal cost.)*

*Proof.* Every adjacent swap inside the prefix $\pi_1, \dots, \pi_{n-1}$ is a feasible insertion changing $F$ by $a_{\pi_{k+1}} - a_{\pi_k}$, so prefix sorting $a_{\pi_1} \le \dots \le a_{\pi_{n-1}}$ is necessary (strictly increasing for a strict minimum). Conversely, with a sorted prefix, any prefix-only insertion preserves $\pi_n$ and cannot decrease $F$ (and strictly increases $F$ when the prefix is strictly increasing).

Now consider insertions that change the last job:
- **Moving $\pi_p$ ($p \le n - 1$) to position $n$:** feasible iff $\pi_p \in E$. The jobs $\pi_{p+1}, \dots, \pi_n$ each shift one slot left (weight $+1$) while $\pi_p$ loses $n - p$ in weight, so
  $$F(\pi') - F(\pi) = \sum_{k=p+1}^{n-1} (a_{\pi_k} - a_{\pi_p}) + (B - a_{\pi_p}).$$
  Because the prefix is sorted, $a_{\pi_k} \ge a_{\pi_p}$ for $p < k \le n - 1$ and $a_{\pi_k} \le a_{\pi_p}$ for $k \le p$, whence $\sum_{k=p+1}^{n-1} (a_{\pi_k} - a_{\pi_p}) = \sum_{k=1}^{n-1} (a_{\pi_k} - a_{\pi_p})_+$ regardless of repeated values at $a_{\pi_p}$.
  - If $a_{\pi_p} < B$, both terms are nonnegative (and $B - a_{\pi_p} > 0$, strictly positive).
  - If $B \le a_{\pi_p} \le A$, then $(a_{\pi_n} - a_{\pi_p})_+ = (B - a_{\pi_p})_+ = 0$, so
    $$F(\pi') - F(\pi) = \sum_{i=1}^n (a_i - a_{\pi_p})_+ - (a_{\pi_p} - B) =: \phi(a_{\pi_p}).$$
    The function $\phi(t) = \sum_{i=1}^n (a_i - t)_+ - (t - B)$ is strictly decreasing in $t$. Since there exists $j^\star \in E$ with $a_{j^\star} = A$ (which lies in the prefix whenever $A > B$), moving every eligible prefix job to position $n$ is nonnegative iff $\phi(A) = \Delta_{\mathrm{ins}}(\pi) \ge 0$ (and when $A > B$, strictly positive for all eligible prefix jobs iff $\Delta_{\mathrm{ins}}(\pi) > 0$).
- **Moving $\pi_n$ to position $q \in \{1, \dots, n - 1\}$:** feasible iff the new last job $\pi_{n-1} \in E$.
  - If $A > B$ and $\Delta_{\mathrm{ins}}(\pi) \ge 0$, then $\sum_{i=1}^n (a_i - A)_+ \ge A - B > 0$, so $\max_i a_i > A$. Since $a_{\pi_n} = B < A$ and the prefix is sorted, $a_{\pi_{n-1}} = \max_i a_i > A = \max_{j \in E} a_j$, forcing $\pi_{n-1} \notin E$. Thus moving $\pi_n$ earlier is infeasible.
  - If $A = B$, then $\pi$ is globally optimal so $F(\pi') \ge F(\pi)$ always. For strictness when $A = B$ and $a_{\pi_1} < \dots < a_{\pi_{n-1}}$: if $\pi_{n-1} \in E$ and $a_{\pi_{n-1}} = B$, swapping $\pi_{n-1}$ and $\pi_n$ is a neutral feasible insertion. If $a_{\pi_{n-1}} < B$, then every prefix job has $a < B$, so moving any eligible prefix job to position $n$ or moving $\pi_n$ left strictly increases $F$. If $a_{\pi_{n-1}} > B$, then $\pi_{n-1} \notin E$ (since $A = B$), so moving $\pi_n$ left is infeasible, and moving any eligible prefix job $\pi_p$ ($p \le n - 2$, $a_{\pi_p} \le B$) to position $n$ crosses $\pi_{n-1}$ and raises $F$ by at least $a_{\pi_{n-1}} - B > 0$. $\square$

### 1.3 Exact Layer-Cake Identity and Strict $2/7$ ($7/5$) Theorem

**Theorem 1 (Sharp first-machine-dominant locality bound).**
*Let $n \ge 1$ and let $a_j, b_j > 0$ satisfy $\min_j a_j \ge \max_j b_j$. For every makespan-preserving insertion-local minimum $\pi$, set $B := a_{\pi_n}$, $A := \max_{j \in E} a_j$, $\Delta_{\mathrm{ins}} := \sum_{i=1}^n (a_i - A)_+ - (A - B) \ge 0$, and $r(u) := \#\{i \in \{1, \dots, n\} : a_i \ge u\}$ for $u > 0$. Then:*
1. *(Exact layer-cake identities)*
   $$F(\pi) - F^\star = \int_B^A r(u)\,du,$$
   $$7 F^\star - 5 F(\pi) = 2 F(\pi) - 7\big(F(\pi) - F^\star\big) = 2\sum_{j=1}^n b_j + \int_0^B r(u)\big(r(u)+1\big)\,du + \int_B^A \big(r(u) - 2\big)^2\,du + 4\Delta_{\mathrm{ins}} + \int_A^\infty r(u)\big(r(u)-1\big)\,du.$$
2. *(Strict bound and explicit slack)* Every term on the right-hand side is nonnegative, and
   $$7 F^\star - 5 F(\pi) \ge 2\sum_{j=1}^n b_j + n(n+1)\min_j a_j > 0.$$
   Consequently,
   $$\frac{F(\pi) - F^\star}{F(\pi)} < \frac{2}{7}, \qquad \frac{F(\pi)}{F^\star} < \frac{7}{5}, \qquad \frac{F(\pi) - F^\star}{F^\star} < \frac{2}{5}.$$
   Equality is never attained for any positive real durations (nor even for nonnegative real durations with $F^\star > 0$ satisfying $\min a \ge \max b$).
3. *(Sharpness and reachability by size $n$)*
   - For $n \in \{1, 2\}$, every insertion-local minimum is globally optimal ($F(\pi) = F^\star$).
   - For $n = 3$, the supremum of $F(\pi)/F^\star$ over strict insertion-local minima is $7/5$, yet uncapped (and $n$-capped) Johnson best-insertion descent always attains $F^\star$ (see Theorem 5).
   - For every $n \ge 4$, the supremum of $F(\pi)/F^\star$ is **exactly $7/5$** (equivalently $(F - F^\star)/F \to 2/7$) for **all three classes**: arbitrary strict local minima, uncapped Johnson best-insertion, and $n$-capped Johnson best-insertion (reached in $1$ move using positive integer durations).

*Proof.* By the layer-cake representation $a_i = \int_0^\infty \mathbf{1}_{a_i \ge u}\,du$, any permutation $\sigma$ has
$$F(\sigma) = \sum_{j=1}^n b_j + \int_0^\infty g_\sigma(u)\,du, \qquad g_\sigma(u) := \sum_{k=1}^n (n - k + 1)\,\mathbf{1}_{a_{\sigma_k} \ge u}.$$
Let $\pi$ be any insertion-local minimum (by Lemma 1, its prefix is sorted nondecreasingly and $\Delta_{\mathrm{ins}} \ge 0$), and let $\pi^\star$ be a global optimum (last job has $a_{\pi^\star_n} = A$, sorted nondecreasing prefix). Evaluate $g_\pi(u)$ and $g_{\pi^\star}(u)$ on the three intervals partitioning $(0, \infty)$:

- **$0 < u \le B$:** Since $B \le A$, both $\pi_n$ and $\pi^\star_n$ satisfy $a \ge u$ (contributing weight $1$). The remaining $r(u) - 1$ jobs with $a_i \ge u$ occupy the rightmost $r(u) - 1$ prefix slots in both sorted prefixes, contributing weights $2, 3, \dots, r(u)$. Hence
  $$g_\pi(u) = g_{\pi^\star}(u) = \sum_{w=1}^{r(u)} w = \frac{r(u)\big(r(u)+1\big)}{2}.$$
- **$B < u \le A$** (empty if $A = B$): In $\pi$, $a_{\pi_n} = B < u$, so all $r(u)$ jobs with $a_i \ge u$ occupy the rightmost $r(u)$ prefix slots with weights $2, 3, \dots, r(u)+1$, giving $g_\pi(u) = \frac{r(u)(r(u)+3)}{2}$. In $\pi^\star$, $a_{\pi^\star_n} = A \ge u$ contributes weight $1$ and the remaining $r(u) - 1$ jobs occupy prefix weights $2, \dots, r(u)$, giving $g_{\pi^\star}(u) = \frac{r(u)(r(u)+1)}{2}$. Thus
  $$g_\pi(u) - g_{\pi^\star}(u) = \frac{r(u)(r(u)+3) - r(u)(r(u)+1)}{2} = r(u).$$
- **$u > A$:** Since $B \le A < u$, neither $\pi_n$ nor $\pi^\star_n$ satisfies $a \ge u$. In both schedules, all $r(u)$ jobs with $a_i \ge u$ occupy prefix weights $2, \dots, r(u)+1$, so
  $$g_\pi(u) = g_{\pi^\star}(u) = \frac{r(u)\big(r(u)+3\big)}{2} = 2 r(u) + \frac{r(u)\big(r(u)-1\big)}{2}.$$

Integrating $g_\pi(u) - g_{\pi^\star}(u)$ over $(0, \infty)$ immediately gives $F(\pi) - F^\star = \int_B^A r(u)\,du$. Next, note that $\int_A^\infty r(u)\,du = \sum_{i=1}^n (a_i - A)_+ = (A - B) + \Delta_{\mathrm{ins}}$. Therefore
$$\int_A^\infty 2 g_\pi(u)\,du = 4\int_A^\infty r(u)\,du + \int_A^\infty r(u)\big(r(u)-1\big)\,du = 4(A - B) + 4\Delta_{\mathrm{ins}} + \int_A^\infty r(u)\big(r(u)-1\big)\,du.$$
Forming $7 F^\star - 5 F(\pi) = 2 F(\pi) - 7(F(\pi) - F^\star)$ and combining $4(A - B) = \int_B^A 4\,du$ with $2g_\pi(u) - 7r(u) = r(u)^2 - 4r(u)$ on $(B, A)$ yields
$$r(u)^2 - 4r(u) + 4 = \big(r(u) - 2\big)^2,$$
which proves the exact five-term identity (for both $A > B$ and $A = B$).

Since $r(u) \in \{0, 1, \dots, n\}$ is an integer everywhere, $r(u)(r(u) - 1) \ge 0$, $(r(u) - 2)^2 \ge 0$, and $\Delta_{\mathrm{ins}} \ge 0$ by Lemma 1. On $(0, \min_j a_j] \subseteq (0, B]$, $r(u) = n$, so $\int_0^B r(u)(r(u)+1)\,du \ge n(n+1)\min_j a_j$. Together with $2\sum_j b_j > 0$, this proves Part 2. Even if $a_j, b_j \ge 0$ were relaxed to allow zeros (with $F^\star > 0$ and $\min a \ge \max b$): any suboptimal local minimum requires $A > B$, hence $\sum (a_i - A)_+ > 0$, so there exists an ineligible job $i \notin E$ with $b_i > b_{\min} \ge 0$, forcing $\min_j a_j \ge \max_j b_j \ge b_i > 0$ and again $n(n+1)\min_j a_j > 0$.

For Part 3:
- **$n \le 2$:** If $n = 2$ and $A > B$, the unique prefix job has $a = A$, so $\sum(a_i - A)_+ = 0 < A - B$, impossible by Lemma 1.
- **$n = 3$ (arbitrary strict local minimum):** For integer $s \ge 2$, set $(a_1, b_1) = (2s+3, 2)$, $(a_2, b_2) = (s+2, 1)$, $(a_3, b_3) = (2, 1)$. Here $\min a = 2 = \max b$, $E = \{2, 3\}$, $\pi = (2, 1, 3)$ has strictly sorted prefix $(s+2, 2s+3)$, $B = 2$, $A = s+2$, and $\Delta_{\mathrm{ins}} = (s+1) - s = 1 > 0$, so $\pi$ is a strict local minimum with $F(2, 1, 3) = 7s + 18$ and unique optimum $F^\star = F(3, 1, 2) = 5s + 18$, giving $F/F^\star = (7s+18)/(5s+18) \to 7/5$ as $s \to \infty$. (Meanwhile, Theorem 5 below proves Johnson best-insertion solves every $n = 3$ instance optimally.)
- **$n = 4$ (1-move Johnson descent):** Take $a = t + (2s, s, 0, 1)$ and $0 < b_2 = b_4 < b_3 < b_1 \le t$ with integer $s \ge 2$. By Theorem 2 below (with $z = t, g = 1, h = s - 1, m = s > h$), Johnson's order `1324` moves uniquely to the strict local minimum `3214` in $1$ move, with $K = 10t + \sum b_j$, $F(3214) = K + 7s + 1$, and $F^\star = F(3412) = K + 5s + 3$, whence $F/F^\star \to 7/5$ and $(F - F^\star)/F \to 2/7$ as $s \to \infty$ (with $t, b$ fixed).
- **Every $n \ge 4$ (1-move Johnson descent):** Let $M := 2n$ and integer $s \ge 2$. Define $n - 4$ front padding jobs $j = 1, \dots, n - 4$ with $(a_j, b_j) = (n + j, n + 1 - j)$ (note $b_1 = n > \dots > b_{n-4} = 5$ and $a_1 = n + 1 < \dots < a_{n-4} = 2n - 4 < M$), and four core jobs
  $$(a_{n-3}, b_{n-3}) = (M + 2s, 4), \quad (a_{n-2}, b_{n-2}) = (M + s, 1), \quad (a_{n-1}, b_{n-1}) = (M, 3), \quad (a_n, b_n) = (M + 1, 1).$$
  Here $\min a = n + 1 > n = \max b$, $E = \{n-2, n\}$, and Johnson's order is
  $$\pi^{(0)} = (1, \dots, n-4, \; n-3, \; n-1, \; n-2, \; n).$$
  Moving any padding job $j \le n - 4$ left crosses strictly smaller $a$'s and moving it right crosses strictly larger $a$'s, so no move of a padding job improves $F$. Moving any core job $c \in \{n-3, n-1, n-2, n\}$ left into a position $\le n - 4$ crosses padding jobs with $a < M \le a_c$, which strictly worsens $F$ relative to stopping at position $n - 3$. Thus every best improving feasible insertion from $\pi^{(0)}$ acts solely within the last four positions $\{n-3, n-2, n-1, n\}$, where the cost changes are identical to the $n = 4$ instance with $z = M, g = 1, h = s - 1, m = s$. By Theorem 2, moving job $n - 3$ to position $n - 1$ is the unique best feasible insertion, yielding
  $$\pi_{\mathrm{trap}} = (1, \dots, n-4, \; n-1, \; n-2, \; n-3, \; n).$$
  Its prefix is strictly increasing and $\Delta_{\mathrm{ins}} = s - (s - 1) = 1 > 0$, so by Lemma 1 it is a strict insertion-local minimum reached in $1$ move (hence identical for uncapped and $n$-capped descent). As $s \to \infty$ with $n$ fixed, $F(\pi_{\mathrm{trap}}) = C_n + 7s$ and $F^\star = C_n^\star + 5s$ for constants $C_n, C_n^\star$ depending only on $n$, so $F(\pi_{\mathrm{trap}})/F^\star \to 7/5$ and $(F(\pi_{\mathrm{trap}}) - F^\star)/F(\pi_{\mathrm{trap}}) \to 2/7$. $\square$

**Structural diagnosis of extremal sequences.** The five-term identity reveals the exact mechanism behind the $7/5$ barrier: approaching $7/5$ requires simultaneously making all five nonnegative terms $o(F)$, which forces $r(u) = 2$ on almost all of $(B, A)$, $r(u) = 1$ on almost all of $(A, a_{\max})$, $\Delta_{\mathrm{ins}} = o(A - B)$ (so $a_{\max} \approx 2A - B$), and $n^2 B = o(A - B)$. In other words, every near-extremal local minimum in FMD is dominated by just **two** large jobs near $A$ and $2A$ sitting immediately before an eligible last job of tiny duration $B$.

---

## 2. Four-Parameter Generalization of Proposition 2

**Theorem 2 (Independent gap and insertion-only escape rise).**
*Let $n = 4$ and let positive real durations satisfy*
$$0 < b_2 = b_4 < b_3 < b_1 \le z = a_3 < c = a_4 < x = a_2 < y = a_1.$$
*Set $g := c - z > 0$, $h := x - c > 0$, and $m := y - x > 0$. Whenever $m \ge h$:*
1. *Johnson's order is `1324`, and `3214` is its **unique** best makespan-preserving insertion neighbor.*
2. *`3214` is a makespan-preserving insertion-local minimum—**strict** if and only if $m > h$ (at $m = h$, `3142` is the unique neutral feasible neighbor, and strict best-insertion still halts at `3214`).*
3. *The unique global optimum is `3412` (attained by a single pair exchange of positions $2$ and $4$), with exact suboptimality gap $F(3214) - F(3412) = 2h$.*
4. *Across **all** paths in the 12-vertex makespan-preserving insertion graph from `3214` to `3412`, the exact minimax temporary increase equals Hajek's depth and is*
   $$H_{\mathrm{ins}}(3214) = m - h,$$
   *attained by the two-insertion path `3214` $\to$ `3142` $\to$ `3412`.*
5. *Reversing the initial Johnson tie starts at `1342`, from which one best insertion reaches `3412`. Even from `1324`, the non-greedy two-insertion path `1324` $\to$ `1342` $\to$ `3412` strictly decreases $F$ at every step (by $h$, then $g + 2h + 2m$).*

*Proof.* Since $b_1 \le z = \min_j a_j$, first-machine dominance holds with $E = \{2, 4\}$ (so the $12$ feasible orders are precisely the $6$ ending in `4` and the $6$ ending in `2`). Because $a_j > b_j$ for every job and $b_1 > b_3 > b_2 = b_4$ with label tie $2 < 4$, Johnson's order is `1324`. Let $F_{\mathrm{trap}} := F(3214) = 4z + 3x + 2y + c + \sum_j b_j$. Direct subtraction of $F(q) - F_{\mathrm{trap}}$ for all $7$ feasible insertion neighbors of `1324` and all $5$ feasible insertion neighbors of `3214` gives:

| From `1324` | $F(q) - F(3214)$ | Sign ($m \ge h$) | From `3214` | $F(q) - F(3214)$ | Sign ($m \ge h$) |
|---|---:|---|---|---:|---|
| **`3214`** | **$0$** | **unique min** | `2314` | $g + h$ | $> 0$ |
| `3124` | $m$ | $> 0$ | `2134` | $2g + 2h + m$ | $> 0$ |
| `1234` | $2g + 2h + 2m$ | $> 0$ | `3124` | $m$ | $> 0$ |
| `2134` | $2g + 2h + m$ | $> 0$ | **`3142`** | **$m - h$** | **$\ge 0$ ($>0$ iff $m>h$)** |
| `1342` | $g + 2m$ | $> 0$ | `1324` | $g + h + 2m$ | $> 0$ |
| `4132` | $2g + m - h$ | $> 0$ | | | |
| `1432` | $2g + 2m$ | $> 0$ | | | |

Furthermore, $F(1324) - F(3214) = g + h + 2m > 0$, proving Parts 1 and 2. For Part 3, $A = x > c$ and $z < c < y$, so `3412` is the unique global optimum by Gupta, Neppalli & Werner (2001, Thm. 10), and $F(3214) - F(3412) = (3x + c) - (3c + x) = 2(x - c) = 2h$.

For Part 4, let $\gamma = (p_0, p_1, \dots, p_L)$ be **any** feasible insertion path from $p_0 = 3214$ to any order $q$ with $F(q) < F(3214)$ (in particular, to $q = 3412$). Because `3214` has strictly increasing prefix $(z, x, y)$, it is the unique minimum among all $6$ feasible orders ending in `4`; hence $p_L$ must end in `2`. Let $r$ be the first index where $p_r$ ends in `4` and $p_{r+1}$ ends in `2`. A single insertion changes the final job from `4` to `2` in only two ways:
- **Type I (insert `2` at position 4):** job `4` shifts to position $3$, so $p_{r+1} \in \{3142, 1342\}$. Since $F(3142) - F_{\mathrm{trap}} = m - h$ and $F(1342) - F_{\mathrm{trap}} = g + 2m > m - h$, we have $F(p_{r+1}) - F_{\mathrm{trap}} \ge m - h$.
- **Type II (move `4` out of position 4):** the old position-3 job becomes last, so $p_r$ must end in `24`, i.e., $p_r \in \{3124, 1324\}$. Already before the transition, $F(3124) - F_{\mathrm{trap}} = m > m - h$ and $F(1324) - F_{\mathrm{trap}} = g + h + 2m > m - h$, so $F(p_r) - F_{\mathrm{trap}} > m - h$.

Thus every path from `3214` to any strictly better feasible order (and in particular to `3412`) attains peak excess at least $m - h$. The two-step path `3214` $\to$ `3142` $\to$ `3412` visits costs $F_{\mathrm{trap}} \to F_{\mathrm{trap}} + (m - h) \to F_{\mathrm{trap}} - 2h$, proving $H_{\mathrm{ins}}(3214) = \text{depth}(3214) = m - h$.

For Part 5, from `1342`, moving `1` to position $3$ yields the unique optimum `3412` directly; and from `1324`, $F(1324) - F(1342) = h > 0$ and $F(1342) - F(3412) = g + 2h + 2m > 0$. $\square$

**Consequences.** Because $h > 0$ and $m - h > 0$ can be chosen independently:
- Setting $g = h = d$ and $m = 2d$ recovers Proposition 2 of the companion computational draft (gap $2d$, escape rise $d$, barrier/gap $= 1/2$, family limit $(F - F^\star)/F \to 2/15$).
- Setting $g = 1, h = s - 1, m = s$ ($s \ge 2$) gives $a = t + (2s, s, 0, 1)$, achieving barrier $1$, gap $2(s - 1)$, barrier/gap $= \frac{1}{2(s-1)} \to 0$, and $(F - F^\star)/F \to 2/7$ ($F/F^\star \to 7/5$).
- Fixing $g = h = 1$ and letting $m \to \infty$ gives gap $2$ with arbitrarily large escape rise $m - 1 \to \infty$ (unbounded barrier-to-gap ratio $(m - 1)/2 \to \infty$, while $F/F^\star \to 1$).

---

## 3. Converged Descent vs. the $n$-Move Cap in First-Machine Dominance

In $n$-move-capped implementations of best-improvement insertion, descent terminates after at most $n$ accepted moves (preserving an $O(n^4)$ worst-case budget). While no trajectory hit the cap in the 1,000-case empirical benchmark of the companion computational draft, **Theorem 1 cannot be transferred silently to the $n$-capped algorithm**, because greedy best-insertion in first-machine dominance can take strictly more than $n$ accepted moves—even when there is a single eligible last job.

**Theorem 3 (Failure of the $n$-move cap to reach a local minimum in FMD).**
*Within the strict first-machine-dominant class $\min_j a_j > \max_j b_j$, Johnson best-insertion descent can require strictly more than $n$ accepted moves to converge:*
1. *($n = 8$, small integer witness) For*
   $$a = (210, 211, 173, 29, 17, 16, 20, 18), \qquad b = (3, 7, 1, 6, 1, 1, 1, 7),$$
   *Johnson's order `28413567` ($M^\star = 695$, $F = 3860$) requires **9 accepted moves** to converge to the global optimum `65874123` ($F^\star = 1823$). The $8$-move cap halts at `65874213` ($F = 1824$), which is **not** a local minimum (swapping `2` and `1` strictly lowers $F$ by $1$).*
2. *($n = 15$, unique eligible last job $|E| = 1$) For*
   $$a = (27614, 97504, 7921, 9190, 19771, 1376, 766, 3777, 694, 2741, 824, 326626, 19785, 1600, 17),$$
   $$b = (15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1),$$
   *job $15$ is the unique eligible last job, so every true insertion-local minimum is globally optimal ($F^\star = 1{,}528{,}967$). Yet Johnson's order $(1, 2, \dots, 15)$ requires **16 accepted moves** to converge, so the $15$-move cap halts strictly suboptimal at $F = 1{,}528{,}981$ (gap $14$, not a local minimum).*

**Mechanism (why elements move more than once).** In the $8$-job trace below, job $7$ ($a_7 = 20$) sits behind job $2$ ($a_2 = 211$) at step $3$, so at step $4$ moving job $7$ to position $2$ yields a larger immediate gain than moving smaller jobs $5, 6$ ($17, 16$) that sit further left. Once job $2$ is cleared past it, job $7$ is inverted with jobs $5$ and $6$ and must move **back right** at step $6$; similarly job $1$ ($210$) overshoots job $2$ ($211$) at step $3$ and must be swapped back at step $9$:

| Step | Order | First-machine durations $(a_{\pi_1}, \dots, a_{\pi_8})$ | $F$ | Move |
|---:|---|---|---:|---|
| 0 | `28413567` | $(211, 18, 29, 210, 173, 17, 16, 20)$ | 3860 | Johnson start ($M^\star = 695$) |
| 1 | `84135627` | $(18, 29, 210, 173, 17, 16, 211, 20)$ | 3057 | job `2` ($1 \to 7$) |
| 2 | `84156273` | $(18, 29, 210, 17, 16, 211, 20, 173)$ | 2629 | job `3` ($4 \to 8$, eligible) |
| 3 | `84562713` | $(18, 29, 17, 16, 211, 20, 210, 173)$ | 2053 | job `1` ($3 \to 7$) |
| 4 | `87456213` | $(18, 20, 29, 17, 16, 211, 210, 173)$ | 1860 | job `7` ($6 \to 2$, overshoots `5,6`) |
| 5 | `87564213` | $(18, 20, 17, 16, 29, 211, 210, 173)$ | 1835 | job `4` ($3 \to 5$) |
| 6 | `85674213` | $(18, 17, 16, 20, 29, 211, 210, 173)$ | 1828 | job `7` ($2 \to 4$, moves back right) |
| 7 | `56874213` | $(17, 16, 18, 20, 29, 211, 210, 173)$ | 1825 | job `8` ($1 \to 3$) |
| **8** | **`65874213`** | $(16, 17, 18, 20, 29, 211, 210, 173)$ | **1824** | **job `5` ($1 \to 2$); $n$-move cap stops here** |
| 9 | `65874123` | $(16, 17, 18, 20, 29, 210, 211, 173)$ | 1823 | job `2` ($6 \to 7$); exact optimum |

At step $8$, the $n$-capped trajectory halts at `(6, 5, 8, 7, 4, 2, 1, 3)` with score `(695, 1824)`, verified independently in [verify_bounds.py](verify_bounds.py). We also observed trajectories of length $12$ ($n=10$), $17$ ($n=15$), and $23$ ($n=20$) in FMD, and $24$ moves for unconstrained pure sorting of $20$ numbers. Whether an $n$-capped FMD trajectory can ever exceed $F/F^\star = 7/5$ remains open (Section 7); in all targeted searches up to $n=20$, the excess remaining at step $n$ when steps $> n$ was tiny because greedy insertion removes large-scale inversions first.

---

## 4. Reverse-Dominance Class ($\min_j b_j \ge \max_j a_j$): Breakdown of $7/5$ and Sharp $n$-Dependent Law

Assume $\min_j b_j \ge \max_j a_j$ with all $a_j, b_j > 0$. Once machine $2$ starts at time $a_{\pi_1}$, induction shows $C_k(\pi) = a_{\pi_1} + \sum_{h=1}^k b_{\pi_h}$, giving the exact formulas of T'Kindt, Gupta & Billaut (ORP3 2001, Theorem 3):
$$M(\pi) = a_{\pi_1} + \sum_{j=1}^n b_j, \qquad F(\pi) = n a_{\pi_1} + \sum_{k=1}^n (n - k + 1) b_{\pi_k}.$$
Let $a_{\min} := \min_j a_j$, $E_1 := \{j : a_j = a_{\min}\}$ (the nonempty set of **eligible first jobs**), and $B^\star := \min_{j \in E_1} b_j$. A permutation $\pi$ is feasible iff $\pi_1 \in E_1$, and $F(\pi) = F^\star$ iff $\pi_1 \in E_1$ has $b_{\pi_1} = B^\star$ and $b_{\pi_2} \le \dots \le b_{\pi_n}$. Because $a_j \le b_j$ for every job, Johnson's rule places all jobs in $U$ sorted by nondecreasing $a_j$ (label ties), so $E_1$ always occupies the prefix $\{1, \dots, |E_1|\}$ of Johnson's order.

### 4.1 Exact Local-Minimum Bound: Unbounded Linear Growth in $n$

**Lemma 4 (RMD insertion-local minimum characterization).**
*For feasible $\pi$ ($\pi_1 \in E_1$) with $B_1 := b_{\pi_1} \ge B^\star$, define $\Delta_{\mathrm{ins}}(\pi) := \sum_{i=1}^n (B^\star - b_i)_+ - (B_1 - B^\star)$. Then $\pi$ is a makespan-preserving insertion-local minimum iff $b_{\pi_2} \le \dots \le b_{\pi_n}$ and $\Delta_{\mathrm{ins}}(\pi) \ge 0$ (strict when $B_1 > B^\star$ iff $b_{\pi_2} < \dots < b_{\pi_n}$ and $\Delta_{\mathrm{ins}}(\pi) > 0$).*

*Proof.* Suffix adjacent swaps force $b_{\pi_2} \le \dots \le b_{\pi_n}$. Moving an eligible suffix job $\pi_p \in E_1$ ($p \ge 2$) to position $1$ changes $F$ by $(p - 1) b_{\pi_p} - B_1 - \sum_{k=2}^{p-1} b_{\pi_k} = \sum_{k=2}^{p-1} (b_{\pi_p} - b_{\pi_k}) - (B_1 - b_{\pi_p}) = \sum_{i=1}^n (b_{\pi_p} - b_i)_+ - (B_1 - b_{\pi_p})$ (using suffix monotonicity and $B_1 \ge b_{\pi_p}$), which is strictly increasing in $b_{\pi_p}$ and therefore minimized at $b_{\pi_p} = B^\star$, where it equals $\Delta_{\mathrm{ins}}(\pi)$. When $B_1 > B^\star$ and $\Delta_{\mathrm{ins}}(\pi) \ge 0$, there exists $i$ with $b_i < B^\star$, so $b_{\pi_2} = \min_i b_i < B^\star$, forcing $\pi_2 \notin E_1$ and making any rightward move of $\pi_1$ infeasible. $\square$

**Theorem 4A (Sharp $n$-dependent locality bound in reverse dominance).**
*Let $n \ge 2$ and let $a_j, b_j > 0$ satisfy $\min_j b_j \ge \max_j a_j$. For every makespan-preserving insertion-local minimum $\pi$, set $r(u) := \#\{i : b_i \ge u\}$ for $u > 0$. Then:*
1. *(Exact layer-cake identities)*
   $$F(\pi) - F^\star = \int_{B^\star}^{B_1} \big(n - r(u)\big)\,du,$$
   $$\begin{aligned}
   (n^2 - n + 1) F^\star - (2n - 1) F(\pi) &= (n - 1)(n - 2) n a_{\min} + (n^2 - 1)\Delta_{\mathrm{ins}}(\pi) \\
   &\quad + \int_0^{B^\star} \frac{n - 1}{2}\big(r(u) - 2\big)\Big((n - 2)\big(r(u) + 1\big) + 2(n + 1)\Big)\,du \\
   &\quad + \int_{B^\star}^{B_1} \frac{r(u) - 1}{2}\Big((n - 1)(n - 2)\big(r(u) + 2\big) + 2(2n - 1)\Big)\,du \\
   &\quad + (n - 1)(n - 2)\int_{B_1}^\infty \frac{r(u)\big(r(u) + 1\big)}{2}\,du.
   \end{aligned}$$
2. *(Strict bound)* For $n = 2$, $F(\pi) = F^\star$. For every $n \ge 3$, every term on the right-hand side is nonnegative (with $r(u) \ge 2$ on $(0, B^\star]$ and $r(u) \ge 1$ on $(B^\star, B_1]$ when $B_1 > B^\star$), and $(n-1)(n-2)n a_{\min} > 0$, yielding the **strict** inequalities
   $$\frac{F(\pi)}{F^\star} < \frac{n^2 - n + 1}{2n - 1} = \frac{n}{2} - \frac{1}{4} + \frac{3}{4(2n - 1)}, \qquad \frac{F(\pi) - F^\star}{F(\pi)} < \frac{(n - 1)(n - 2)}{n^2 - n + 1}.$$
3. *(Exact tightness for every $n \ge 3$)* Set $a = (1, 1, 2, \dots, 2)$, $b_j = j - 1$ for $j = 3, \dots, n$, $b_2 = S$, and $b_1 = (n - 1)S - \sum_{j=3}^n (j - 1) - 1$ for large integer $S$. Then $\pi = (1, 3, 4, \dots, n, 2)$ is a **strict** insertion-local minimum with $\Delta_{\mathrm{ins}} = 1$ and
   $$\lim_{S \to \infty} \frac{F(\pi)}{F^\star} = \frac{n^2 - n + 1}{2n - 1} \qquad \Big(\text{values: } n=3 \mapsto \tfrac{7}{5},\; n=4 \mapsto \tfrac{13}{7},\; n=5 \mapsto \tfrac{7}{3},\; n \to \infty \sim \tfrac{n}{2}\Big).$$

*Proof.* Write $F(\sigma) = n a_{\min} + \int_0^\infty h_\sigma(u)\,du$. For $0 < u \le B^\star$, both $\pi_1$ and $\pi^\star_1$ have $b \ge u$ (weight $n$) and the remaining $r(u) - 1$ jobs sit in the rightmost suffix slots (weights $1, \dots, r(u) - 1$), so $h_\pi(u) = h_{\pi^\star}(u) = n + \frac{r(u)(r(u)-1)}{2}$. Note that if $B_1 > B^\star$, both $\pi_1$ and $j^\star$ satisfy $b \ge u$ on $(0, B^\star]$, so $r(u) \ge 2$ there; if $B_1 = B^\star$, the bound holds trivially since $F(\pi) = F^\star$ and $(n^2-n+1) - (2n-1) = (n-1)(n-2) > 0$ for $n \ge 3$. (In fact, checking $B_1 = B^\star$ directly: $\int_0^{B^\star} (n - r)\,du = \Delta_{\mathrm{ins}}$ and $(n^2-n+1)h_{\pi^\star} - (2n-1)h_{\pi^\star} = (n-1)(n-2)(n + r(r-1)/2)$, which matches $(n^2-1)(n-r) + \frac{n-1}{2}(r-2)((n-2)(r+1)+2(n+1))$ identically as a polynomial in $r$!)

For $B^\star < u \le B_1$: in $\pi$, $\pi_1$ has $b = B_1 \ge u$ (weight $n$) and the other $r(u) - 1$ jobs sit at weights $1, \dots, r(u)-1$, giving $h_\pi(u) = n + \frac{r(u)(r(u)-1)}{2}$; in $\pi^\star$, $\pi^\star_1$ has $b = B^\star < u$, so all $r(u)$ jobs sit at weights $1, \dots, r(u)$, giving $h_{\pi^\star}(u) = \frac{r(u)(r(u)+1)}{2}$. Thus $h_\pi(u) - h_{\pi^\star}(u) = n - r(u)$ (and $r(u) \ge 1$ since $b_{\pi_1} = B_1 \ge u$). For $u > B_1$, $h_\pi(u) = h_{\pi^\star}(u) = \frac{r(u)(r(u)+1)}{2}$.

Integrating gives $F(\pi) - F^\star = \int_{B^\star}^{B_1} (n - r(u))\,du$. Next, $\int_0^{B^\star} (n - r(u))\,du = \sum_{i=1}^n (B^\star - b_i)_+ = (B_1 - B^\star) + \Delta_{\mathrm{ins}}(\pi)$, so
$$(n^2 - 1)(B_1 - B^\star) + (n^2 - 1)\Delta_{\mathrm{ins}}(\pi) = \int_0^{B^\star} (n^2 - 1)(n - r(u))\,du.$$
Writing $(n^2 - n + 1) F^\star - (2n - 1) F(\pi) = (n - 1)(n - 2) F^\star - (2n - 1)(F(\pi) - F^\star)$, subtracting $(n^2 - 1)(n - r)$ on $(0, B^\star]$ and adding $(n^2 - 1)$ on $(B^\star, B_1]$ gives the two polynomial identities
$$(n - 1)(n - 2)\!\left(n + \frac{r(r-1)}{2}\right) - (n^2 - 1)(n - r) = \frac{n - 1}{2}(r - 2)\big((n - 2)(r + 1) + 2(n + 1)\big),$$
$$(n - 1)(n - 2)\frac{r(r+1)}{2} + (n^2 - 1) - (2n - 1)(n - r) = \frac{r - 1}{2}\big((n - 1)(n - 2)(r + 2) + 2(2n - 1)\big),$$
which establishes Part 1 and Part 2. For Part 3, $F(\pi) = n(n - 1)S + S + O(1) = (n^2 - n + 1)S + O(1)$ while $F^\star = nS + (n - 1)S + O(1) = (2n - 1)S + O(1)$. $\square$

**Why the two dominant-machine regimes are asymmetric.** In $\sum_{k=1}^n (n - k + 1) x_{\pi_k}$, fixing the **last** job (weight $1$, FMD) forces the optimal job to cross *larger* jobs whose own cost in $F^\star$ scales with the barrier, capping the ratio at $7/5$. Fixing the **first** job (weight $n$, RMD) forces the optimal job to cross $n - 2$ *arbitrarily tiny* jobs ($b_i \to 0^+$), which contribute $o(1)$ to $F^\star$ yet build a barrier of $(n - 2)B^\star$, permitting $B_1 \approx (n - 1)B^\star$ at weight $n$.

### 4.2 Refutation of $7/5$ for Johnson Best-Insertion in RMD (and Constant Bound for $|E_1|=2$)

Because Johnson's order places all of $E_1$ contiguously at the front, the arbitrary local minima of Theorem 4A are not reached directly. Nevertheless, **the $7/5$ bound still fails for Johnson best-insertion descent (both uncapped and $n$-capped) starting at $n = 6$**.

**Theorem 4B (Explicit 2-move Johnson refutation of $7/5$ in RMD, $n \ge 6$).**
*For every integer $k \ge 3$ ($n = k + 3 \ge 6$), let $T := \sum_{j=5}^{k+3} j = \frac{(k-1)(k+8)}{2}$ and choose any integer $S \ge 2T + 10$. Set*
$$M := (k + 1)S - T - 5, \qquad L := kM - 2S - 2T + 4k + 5,$$
*and define the $n$-job instance with $\min_j b_j = 4 = \max_j a_j$:*
- *Job $1$: $(1, M)$; Job $2$: $(1, S)$;*
- *Jobs $3, \dots, k + 1$: $(2, j + 2)$ (i.e., $b$-values $5, 6, \dots, k + 3$);*
- *Job $k + 2$: $(3, L)$; Job $k + 3$: $(4, 4)$.*

*Then from Johnson's order $(1, 2, \dots, n)$, both uncapped and $n$-capped best-insertion take **exactly 2 moves**, halting at the strict insertion-local minimum $\pi_{\mathrm{trap}} = (1, k+3, 3, 4, \dots, k+1, 2, k+2)$ (exact escape rise $1$), with*
$$\lim_{S \to \infty} \frac{F(\pi_{\mathrm{trap}})}{F^\star} = \frac{2k + 3}{k + 3} = \frac{2n - 3}{n} = 2 - \frac{3}{n}, \qquad \lim_{S \to \infty} \frac{F(\pi_{\mathrm{trap}}) - F^\star}{F(\pi_{\mathrm{trap}})} = \frac{n - 3}{2n - 3}.$$
*In particular, for $k = 3$ ($n = 6$) and $S = 40$, the integer instance*
$$(1, 144),\; (1, 40),\; (2, 5),\; (2, 6),\; (3, 347),\; (4, 4)$$
*produces `123456` $\to$ `162345` $\to$ `163425` ($M^\star = 547$, $F = 1355$), a strict local minimum with exact optimum `263415` ($F^\star = 939$), giving*
$$\frac{F}{F^\star} = \frac{1355}{939} \approx 1.443024 > \frac{7}{5}, \qquad \frac{F - F^\star}{F} = \frac{416}{1355} \approx 0.307011 > \frac{2}{7}.$$

*Proof.* Since $S \ge 2T + 10$ and $k \ge 3$, we have $4 < 5 < \dots < k + 3 < S < M < L$ and $a_j \le b_j$ for all $j$, so Johnson's order is $(1, 2, \dots, n)$ with $E_1 = \{1, 2\}$.

- **Step 0** from $(1, 2, 3, \dots, k+1, k+2, k+3)$: moving job $k + 3$ ($b = 4$) to position $2$ leaves $1 \in E_1$ first and has gain
  $$G^\star_0 = (S - 4) + \sum_{j=5}^{k+3} (j - 4) + (L - 4) = L + S + T - 4k - 4 = kM - S - T + 1.$$
  Comparing every other feasible insertion: moving $k+3$ to a position $> 2$ crosses a strict subset of jobs $> 4$; moving $k+2$ ($L$) right crosses only $4$, gaining $L - 4 < G^\star_0$; moving any $j \in \{3, \dots, k+1\}$ gains at most $S - b_j < S < G^\star_0$; moving $2$ to pos $1$ gains $M - S < G^\star_0$, and moving $2$ right gains at most $(k-1)S - T < G^\star_0$; moving $1$ ($M$) right (feasible because $2 \in E_1$ becomes first) gains at most $kM - S - T = G^\star_0 - 1$ before $k+2$, drops upon crossing $L > M$, and at position $n$ gives $G(1 \to n) = (k+2)M - S - T - L - 4$, with
  $$G^\star_0 - G(1 \to n) = (k - 2)M - 2S - 2T + 4k + 10 \ge (k - 1)S - 3T + 4k + 5 \ge T + 25 > 0.$$
  Hence moving $k + 3$ to position $2$ is the unique best move, yielding $(1, k+3, 2, 3, \dots, k+1, k+2)$.
- **Step 1:** Job $1$ can no longer move right (putting $k + 3 \notin E_1$ first is infeasible). Moving job $2$ ($S$) right past $3, \dots, k+1$ (just before $L$) gains $G^\star_1 = (k - 1)S - T$. Moving job $2$ to position $1$ crosses $1$ ($M$) and $k+3$ ($4$), gaining $(M - S) - (S - 4) = M - 2S + 4 = (k - 1)S - T - 1 = G^\star_1 - 1$. Every other suffix move has smaller gain (at most $S - 5 < G^\star_1$ since $k \ge 3$ and $S \ge 2T + 10$). Thus moving job $2$ before $k + 2$ is uniquely best, reaching $\pi_{\mathrm{trap}} = (1, k+3, 3, \dots, k+1, 2, k+2)$.
- **Termination and limit:** The suffix of $\pi_{\mathrm{trap}}$ has strictly increasing $b$-values $(4, 5, \dots, k+3, S, L)$, and $\Delta_{\mathrm{ins}}(\pi_{\mathrm{trap}}) = (S - 4) + ((k-1)S - T) - (M - S) = +1 > 0$. By Lemma 4, $\pi_{\mathrm{trap}}$ is a strict local minimum (and moving $2$ to position $1$ followed by moving $1$ before $L$ shows exact escape rise $1$). Finally, $F(\pi_{\mathrm{trap}}) = ((k+3)(k+1) + 2 + (k^2+k-2))S + O(1) = (k+1)(2k+3)S + O(1)$ and $F^\star = ((k+3) + 2(k+1) + (k^2+k-2))S + O(1) = (k+1)(k+3)S + O(1)$, yielding $(2k+3)/(k+3) = (2n-3)/n$. $\square$

*(Remark: for $k = 2$, $n = 5$, choosing $L > 2M - S - 2$ gives a 2-move Johnson family approaching $11/8 = 1.375 < 7/5$; at $n = 4$, $|E_1| = 3$ admits a 1-move Johnson trap such as $a=(1,1,1,2), b=(53,30,51,2)$ with $F/F^\star = 111/95 \approx 1.1684$.)*

**Theorem 4C (Constant upper bound for RMD Johnson descent when $|E_1| = 2$).**
*Under $\min_j b_j \ge \max_j a_j$ with $|E_1| = 2$, uncapped Johnson best-insertion descent to convergence always satisfies*
$$\frac{F(\pi_{\mathrm{end}})}{F^\star} < 3 \qquad \Longleftrightarrow \qquad \frac{F(\pi_{\mathrm{end}}) - F^\star}{F(\pi_{\mathrm{end}})} < \frac{2}{3}.$$

*Proof.* Write $E_1 = \{e_0, j^\star\}$ with $B_1 := b_{e_0} > B^\star := b_{j^\star}$ (if $\pi_{\mathrm{end}, 1} = j^\star$ or $B_1 = B^\star$, then $F(\pi_{\mathrm{end}}) = F^\star$). Let $\sigma^{(0)}, \dots, \sigma^{(T)} = \pi_{\mathrm{end}}$ be the trajectory, and let $t_0 \in \{0, \dots, T\}$ be the last index where position $1$ became $e_0$ (so $\sigma^{(t)}_1 = e_0$ for all $t \ge t_0$). We claim $\sigma^{(t_0)}_2 = j^\star$:
- If $t_0 = 0$, $E_1 = \{e_0, j^\star\}$ forms positions $1, 2$ of Johnson's order, so $\sigma^{(0)}_2 = j^\star$.
- If $t_0 > 0$, then $\sigma^{(t_0 - 1)}_1 = j^\star$. Could $j^\star$ move right to some position $q \ge 2$ with $e_0$ in position $2$? No, because moving $e_0$ from position $2$ to $q$ is feasible and beats moving $j^\star$ from $1$ to $q$ by $(q - 1)(B_1 - B^\star) > 0$. Thus $e_0$ must have jumped left into position $1$ at step $t_0 - 1 \to t_0$, shifting $j^\star$ into position $2$, so $\sigma^{(t_0)}_2 = j^\star$.

At the final local minimum $\sigma^{(T)}$, Lemma 4 implies $\min_i b_i < B^\star$, so $\sigma^{(T)}_2 \ne j^\star$. Hence there exists a first step $t^\star \ge t_0$ with $\sigma^{(t^\star)}_2 = j^\star$ and $\sigma^{(t^\star + 1)}_2 \ne j^\star$. Set $\sigma := \sigma^{(t^\star)} = (e_0, j^\star, \sigma_3, \dots, \sigma_n)$. Since $\sigma^{(t^\star + 1)}_1 = e_0$, the move at step $t^\star$ cannot displace $e_0$ from position $1$. Neither can it move $j^\star$ right to any $q \ge 3$, because moving $e_0$ to $q$ (feasible since $j^\star \in E_1$ becomes first) strictly beats moving $j^\star$ to $q$ by $(q - 1)(B_1 - B^\star) > 0$. Therefore, step $t^\star$ must insert some ineligible job $\sigma_j$ ($j \ge 3$) into position $2$, with gain
$$G_{\sigma_j \to 2} = \sum_{r=2}^{j-1} (b_{\sigma_r} - b_{\sigma_j}) < B^\star + \sum_{r=3}^n b_{\sigma_r}.$$
Because greedy chose this move over moving $e_0$ to position $n$ (feasible since $j^\star \in E_1$), whose gain is $(n - 1)B_1 - B^\star - \sum_{r=3}^n b_{\sigma_r}$, we obtain
$$B^\star + \sum_{r=3}^n b_{\sigma_r} > \frac{n - 1}{2} B_1.$$
In $\pi^\star$, job $j^\star$ has weight $n$ and every other job has weight at least $1$, plus $n a_{\min} > 0$, so
$$F^\star > n B^\star + B_1 + \sum_{r=3}^n b_{\sigma_r} = (n - 1)B^\star + B_1 + \Big(B^\star + \sum_{r=3}^n b_{\sigma_r}\Big) > \frac{n + 1}{2} B_1 + (n - 1)B^\star.$$
Meanwhile, Theorem 4A gives $F(\pi_{\mathrm{end}}) - F^\star = \int_{B^\star}^{B_1}(n - r(u))\,du \le (n - 1)(B_1 - B^\star)$. Hence
$$2 F^\star - \big(F(\pi_{\mathrm{end}}) - F^\star\big) > (n + 1)B_1 + 2(n - 1)B^\star - (n - 1)(B_1 - B^\star) = 2 B_1 + 3(n - 1)B^\star > 0,$$
proving $F(\pi_{\mathrm{end}}) < 3 F^\star$. $\square$

---

## 5. General Two-Machine Flow Shop: What Fails and What Survives

### 5.1 What Fails in General Instances
Because the reverse-dominance class is a subset of unrestricted two-machine flow shops, every failure in Section 4 carries over immediately:
1. Arbitrary insertion-local minima have unbounded ratio $\sup F/F^\star \ge (n^2 - n + 1)/(2n - 1) \sim n/2$ (and $(F - F^\star)/F \to 1$).
2. Both uncapped and $n$-capped Johnson best-insertion violate $7/5$ starting at $n = 6$ (witness $1355/939 \approx 1.443$, savings fraction $0.307 > 2/7$) and approach at least $F/F^\star = 2$ (savings fraction $1/2$) as $n \to \infty$.
3. Unlike both dominant-machine regimes—where pair-exchange local optimality implies global optimality—unrestricted instances defeat even the union of insertion and pair exchange (e.g., six-job witnesses in the companion computational draft with combined positive barriers $+1$ and $+4$).

### 5.2 What Survives: Universal Exactness for $n \le 3$

**Theorem 5 (Universal 3-job exactness of Johnson + best insertion).**
*For every unrestricted two-machine flow-shop instance with $n \le 3$ and arbitrary positive real durations $a_j, b_j > 0$, starting from **any** Johnson order (with standard partition $U = \{j : a_j \le b_j\}$ ordered by nondecreasing $a_j$ followed by $V = \{j : a_j > b_j\}$ ordered by nonincreasing $b_j$, and arbitrary tie-breaking within equal keys), best-improvement makespan-preserving insertion attains a global lexicographic optimum $(M^\star, F^\star)$ in **at most 2 accepted moves** (hence both uncapped and $n$-capped descent are exact). Consequently, $n = 4$ is the universal minimum failure size.*

*Proof.* The cases $n = 1$ and $n = 2$ are trivial (at $n = 2$ both permutations are insertion neighbors, so $\le 1$ move suffices). Let $n = 3$ and relabel jobs so the starting Johnson order is $(1, 2, 3)$. Every permutation of $\{1, 2, 3\}$ except the exact reversal $(3, 2, 1)$ lies in $\mathcal{N}_{\mathrm{ins}}(1, 2, 3)$. Thus:
- If some global optimum is $\ne (3, 2, 1)$, either $(1, 2, 3)$ is optimal ($0$ moves) or an optimum lies in $\mathcal{N}_{\mathrm{ins}}(1, 2, 3)$ ($1$ move).
- If $(3, 2, 1)$ is the unique global optimum and $(1, 2, 3)$ is **not** an insertion-local minimum, step $1$ moves to some strictly improving feasible $q \notin \{(1,2,3), (3,2,1)\}$; since $(3, 2, 1)$'s sole non-neighbor in $S_3$ is $(1, 2, 3)$, $(3, 2, 1) \in \mathcal{N}_{\mathrm{ins}}(q)$, so step $2$ reaches $(3, 2, 1)$ ($2$ moves; this is attained, e.g., at $a = (3, 2, 1), b = (1, 1, 1)$).

It therefore suffices to prove that $(1, 2, 3)$ can **never** be a suboptimal insertion-local minimum with $(3, 2, 1)$ feasible and $F(3, 2, 1) < F(1, 2, 3)$. Assume for contradiction that $M(3, 2, 1) = M(1, 2, 3) = M^\star$, $F(3, 2, 1) < F(1, 2, 3)$, and every feasible $q \in \{(2,1,3), (1,3,2), (2,3,1), (3,1,2)\}$ has $F(q) \ge F(1, 2, 3)$.

Write $S_a = a_1 + a_2 + a_3$ and $S_b = b_1 + b_2 + b_3$. For any permutation $(x, y, z)$, $M(x, y, z) = S_b + I_3(x, y, z)$ with
$$I_3(x, y, z) = \max\big(t_1, t_2, t_3\big) := \max\big(a_x,\;\; a_x + a_y - b_x,\;\; S_a - S_b + b_z\big),$$
and for any feasible permutation ($C_3 = M^\star$),
$$F(x, y, z) - M^\star = C_1 + C_2 = 2a_x + b_x + b_y + \max(b_x, a_y).$$
There are four possible memberships of $(1, 2, 3)$ in $U = \{a \le b\}$ and $V = \{a > b\}$:

1. **Case `UUU` ($a_i \le b_i$ for all $i$, $a_1 \le a_2 \le a_3$):**
   In $(3, 2, 1)$, $t_2(321) = a_3 + (a_2 - b_3) \le a_3$ and $t_3(321) = a_3 + (a_2 - b_3) + (a_1 - b_2) \le a_3$ (since $a_1 \le a_2 \le a_3 \le b_3$ and $a_1 \le a_2 \le b_2$), so $I_3(321) = a_3$.
   Because $b_3 \ge a_3 \ge a_2$, $C_1 + C_2(321) = 2a_3 + 2b_3 + b_2$. If $b_1 \le a_2$, then $C_1 + C_2(123) = 2a_1 + b_1 + b_2 + a_2 \le 4a_3 + b_2 \le 2a_3 + 2b_3 + b_2 = C_1 + C_2(321)$, contradicting $F(321) < F(123)$. Thus $b_1 > a_2 \ge a_1$, giving $a_1 - b_1 < 0$. Then $t_2(123) = a_1 + (a_2 - b_1) < a_1 \le a_3$ and $t_3(123) = a_3 + (a_1 - b_1) + (a_2 - b_2) < a_3$. Hence $I_3(123) = I_3(321) = a_3$ forces $t_1(123) = a_1 = a_3$, so $a_1 = a_2 = a_3 =: a \le b_i$ for all $i$. Every permutation then has $I_3 = a$ (all $6$ feasible) and $C_1 + C_2(x, y, z) = 2a + 2b_x + b_y$. Local optimality at $(1, 2, 3)$ against $(2, 1, 3)$ and $(1, 3, 2)$ yields $b_2 \ge b_1$ and $b_3 \ge b_2$, contradicting $F(321) < F(123) \iff b_3 < b_1$.

2. **Case `VVV` ($a_i > b_i$ for all $i$, $b_1 \ge b_2 \ge b_3$):**
   In $(3, 2, 1)$, $t_3(321) - t_2(321) = a_1 - b_2 > b_1 - b_2 \ge 0$ and $t_3(321) - t_1(321) = (a_1 - b_2) + (a_2 - b_3) > 0$, so $I_3(321) = S_a - S_b + b_1$. In $(1, 2, 3)$, $t_1(123) = I_3(321) - (a_2 - b_2) - (a_3 - b_3) < I_3(321)$, $t_2(123) = I_3(321) - (a_3 - b_3) - (b_1 - b_2) < I_3(321)$, and $t_3(123) = S_a - S_b + b_3 \le I_3(321)$. Thus $I_3(123) = I_3(321)$ forces $b_1 = b_2 = b_3 =: b < a_i$ for all $i$. Every permutation is then feasible with $C_1 + C_2(x, y, z) = 2a_x + a_y + 2b$. Local optimality against $(2, 1, 3)$ and $(1, 3, 2)$ yields $a_2 \ge a_1$ and $a_3 \ge a_2$, contradicting $F(321) < F(123) \iff a_3 < a_1$.

3. **Case `UUV` ($a_1 \le b_1$, $a_2 \le b_2$, $a_1 \le a_2$, and $a_3 > b_3$):**
   Compare each term of $I_3(123)$ against $I_3(321)$:
   $$t_1(123) = a_1 \le a_2 < a_2 + (a_3 - b_3) = t_2(321) \le I_3(321),$$
   $$t_2(123) = a_2 + (a_1 - b_1) \le a_2 < t_2(321) \le I_3(321),$$
   $$t_3(123) = a_3 + (a_1 - b_1) + (a_2 - b_2) \le a_3 = t_1(321) \le I_3(321).$$
   Equality $I_3(123) = I_3(321)$ forces $a_1 = b_1$, $a_2 = b_2$, and $t_2(321) \le a_3 \iff a_2 \le b_3$, so $a_1 = b_1 \le a_2 = b_2 \le b_3 < a_3$. Then $C_1 + C_2(123) = 3a_1 + 2a_2 \le 5a_2 < 2a_3 + 2b_3 + a_2 = C_1 + C_2(321)$, contradicting $F(321) < F(123)$.

4. **Case `UVV` ($a_1 \le b_1$, $a_2 > b_2$, $a_3 > b_3$, and $b_2 \ge b_3$):**
   Compare each term of $I_3(123)$ against $I_3(321)$:
   $$t_1(123) = a_1 < a_1 + (a_2 - b_2) + (a_3 - b_3) = t_3(321) \le I_3(321),$$
   $$t_2(123) = a_2 + (a_1 - b_1) \le a_2 < a_2 + (a_3 - b_3) = t_2(321) \le I_3(321),$$
   $$t_3(123) = (a_2 + a_3 - b_3) + (a_1 - b_1) + (b_3 - b_2) \le a_2 + a_3 - b_3 = t_2(321) \le I_3(321).$$
   Equality $I_3(123) = I_3(321)$ forces $a_1 = b_1$, $b_2 = b_3$, and $t_3(321) \le t_2(321) \iff a_1 \le b_2$, so $a_1 = b_1 \le b_2 = b_3 < a_2, a_3$. Then $C_1 + C_2(123) = 3a_1 + b_2 + a_2 \le 4b_2 + a_2 < 2a_3 + 2b_2 + a_2 = C_1 + C_2(321)$, contradicting $F(321) < F(123)$. $\square$

---

## 6. Relation to Prior Work and Priority Disclaimer

The closed-form dominant-machine formulas, optimal endpoint tie rules, neighborhood connectivity, and an earlier five-job strict trap all predate the companion computational draft and the present analysis:

- **Optimal dominant-machine endpoint rules.** Gupta, Neppalli & Werner (2001, *Int. J. Prod. Econ.* 69(3), 323–338, [DOI](https://doi.org/10.1016/S0925-5273(00)00039-6); author manuscript §4, Case 2, **Theorem 10**, eqs. 17–21) established the exact first-machine-dominant formulas ($\min a \ge \max b$) and the optimal last-job tie rule (minimum $b_j$, breaking ties by **maximum $a_j$**, then sorting the remaining jobs in nondecreasing $a_j$). T'Kindt, Gupta & Billaut (ORP3 2001, Paris, §II, **Theorems 2–3**, p. 2; expanded in *Comput. Oper. Res.* 30(4), 505–526, 2003, [DOI](https://doi.org/10.1016/S0305-0548(02)00021-7)) state both dominant-machine endpoint rules, including the reverse-dominance rule ($\max a \le \min b$: minimum $a_j$ with **minimum $b_j$** first, suffix sorted by $b_j$). Xiang, Tang & Cheng (2000, *Int. J. Prod. Econ.* 66, 53–57) independently decomposed completion times under general dominating machines.
- **Single-machine deadline equivalence.** Under $\min a \ge \max b$, setting $p_j = a_j$ and deadlines $D_j = M^\star - b_j = \sum_i a_i + b_{\min} - b_j$ yields an exact bijection of feasible schedules, insertion/swap moves, and cost differences with $1 \mid \bar{d}_j \mid \sum C_j$. The optimal backward endpoint rule is therefore a special case of Smith (1956, *Naval Res. Logist. Q.* 3, 59–66, §V) and Hoogeveen & van de Velde (1995, *Oper. Res. Lett.* 17, 205–208, §2, Algorithm I).
- **Makespan-preserving shift/interchange local search.** Gupta & Werner (1999) and Gupta, Hennig & Werner (2002, *Comput. Oper. Res.* 29(2), 123–149, [DOI](https://doi.org/10.1016/S0305-0548(00)00061-7), §2, **Theorem 1** and §8) studied best-improvement makespan-preserving shift (insertion) and pairwise-interchange neighborhoods, proved connectivity of the minimum-makespan subgraph via adjacent interchanges, and empirically observed advantages of pairwise interchanges over shifts. Connectivity permits temporary cost increases and does not by itself supply a locality ratio or minimax barrier.
- **Earlier five-job strict insertion trap.** Abdul-Razaq & Motair (2018, *Muthanna J. Pure Sci.* 5(1), 36–47, [DOI](https://doi.org/10.52113/2/05.01.2018/36-47), **Example 4.1**, physical PDF p. 6; attributing the input data to Rajendran 1992, *J. Oper. Res. Soc.* 43, 871–884, [DOI](https://doi.org/10.1057/jors.1992.126)) publish $a = (15, 5, 16, 5, 7)$, $b = (19, 10, 12, 20, 12)$ with schedule `25431` at $(78, 226)$ and optimal `25134` at $(78, 224)$. Independent enumeration (re-verified in [verify_bounds.py](verify_bounds.py)) confirms `25431` is a strict insertion-local minimum with exact escape rise $6$ (path `25431` $\to$ `25143` $\to$ `25134`) and a 1-swap optimum, while **both** Johnson tie orders `24513` and `42513` reach `25134` directly in one best insertion, bypassing the trap.
- **Minimax depth and scheduling locality gaps.** The minimax temporary rise mirrors Hajek's depth (1988, *Math. Oper. Res.* 13, 311–329, §1). Worst-case locality-gap analysis for jump/shift neighborhoods in scheduling has been studied primarily for parallel-machine makespan and total completion time (e.g., Schuurman & Vredeveld 2007, *INFORMS J. Comput.* 19, 52–63; Brueggemann, Hurink, Vredeveld & Woeginger on VLSN neighborhoods).

**Priority and search-scope disclaimer.** Targeted open-web searches across bicriteria two-machine flow shops, makespan-preserving shift/insertion local search, and single-machine deadline scheduling ($1 \mid \bar{d}_j \mid \sum C_j$) did not locate a published theorem establishing the exact $7/5$ ($2/7$) first-machine-dominant locality bound, the $(n^2 - n + 1)/(2n - 1)$ reverse-dominance bound, the $n$-move cap witnesses, or the universal $n = 3$ exactness theorem. However, open-web search is bounded (paywalled articles—including Rajendran 1992, Gupta, Palanimuthu & Chen 1999, Gupta & Werner 1999, and the full publisher text of T'Kindt, Gupta & Billaut 2003—as well as theses and older technical reports were not exhaustively inspected). A distinct construction or proof does **not** establish historical priority, and no claim of historical priority is made here.

---

## 7. Independent Validation and Open Problems

### 7.1 Independent Exact Verification
Running `python3 verify_bounds.py` executes zero-dependency exact integer and `fractions.Fraction` checks (reproducing the schedule recurrence via two independent formulations, exact subset Pareto-frontier DP, and exhaustive permutation enumeration) and writes [verification_results.json](verification_results.json):
- **Theorem 1 & Lemma 1:** Exact 5-term layer-cake identity and weak/strict characterization verified across $9$ hand-crafted boundary/degeneracy cases (including $n=1, 2$, $\min a = \max b$, $|E|=1$, $|E|=n$, repeated $a$-values, weak boundary $m = h$, exact rationals, and $A = B$ strict insertion minima with non-unique global optima) plus $3{,}113$ local minima across $n \in \{3, 4, 5, 6, 8, 10, 12\}$; $0$ violations of $F/F^\star < 7/5$.
- **Sharp FMD families:** Verified $n = 3$ strict local-minimum family (approaching $7/5$ at $s = 10^4$: $70018/50018 \approx 1.39986$, while Johnson best-insertion attains $F^\star$ in $\le 1$ move); $n = 4$ family $a = t + (2s, s, 0, 1)$ ($s = 10^4$: $70038/50040 \approx 1.39964$, $(F-F^\star)/F \approx 0.28553$); and the padded 1-move Johnson family for $n \in \{4, 5, 6, 8, 10, 20, 50\}$ (e.g., $n = 10, s = 10^5$: $700845/500847 \approx 1.39932$).
- **Theorem 2:** Verified all $7$ neighbors of `1324`, all $5$ neighbors of `3214`, exact gap $2h$, exact escape rise $m - h$ across all feasible paths, tie reversal `1342`, and monotone path `1324` $\to$ `1342` $\to$ `3412` on $7$ integer and rational settings spanning barrier/gap $\in \{0, 1/22, 1/18, 1/2, 29/30, 15/4\}$.
- **Theorem 3 ($n$-move cap):** Verified both the $8$-job $9$-move witness and the $15$-job $|E|=1$ $16$-move witness (both uncapped and $n$-capped traces).
- **Theorem 4 (RMD):** Exact 5-term RMD layer-cake identity verified on $949$ local minima across $n = 2 \dots 10$; tightness of $(n^2-n+1)/(2n-1)$ verified up to $n = 20$ ($38097720/3901330 \approx 9.7653$ vs. $127/13 \approx 9.7692$); 6-job Johnson refutation `1355/939` verified against exhaustive enumeration and exact DP; general 2-move Johnson family verified up to $n = 43$ ($1.9301$ vs. limit $83/43 \approx 1.9302$); $|E_1|=2$ bound $F/F^\star < 3$ verified on every $|E_1|=2$ trial.
- **Theorem 5 ($n = 3$ general exactness):** Exhaustively verified on all $6^6 = 46{,}656$ instances in $\{1, \dots, 6\}^6$ plus $10{,}500$ valid Johnson starts across $10{,}000$ wide-range random instances; $0$ misses, max moves $= 2$.
- **Abdul-Razaq & Motair (2018) Example 4.1:** Independently re-verified $(M^\star, F^\star) = (78, 224)$, strict trap `25431` at $226$, escape rise $6$, and 1-move optimality from both Johnson starts.

### 7.2 Open Problems
1. **Worst-case ratio of $n$-capped Johnson descent in FMD.** Theorem 3 shows the $n$-move cap can halt before reaching a local minimum, even when $|E| = 1$. Does $F(\pi^{(n)})/F^\star < 7/5$ nonetheless hold for all $n$-capped FMD trajectories from Johnson's order, or can an adversarial trajectory stay strictly above $7/5$ after $n$ accepted moves? What is the worst-case number of accepted moves $T_{\max}(n)$ of best-improvement insertion in FMD (or even for pure sorting of $\sum (n-k+1)a_{\pi_k}$)?
2. **Exact Johnson-reachable supremum in RMD.** Theorem 4B shows $\sup F/F^\star \ge 2$ for Johnson best-insertion in RMD, while Theorem 4C proves $F/F^\star < 3$ whenever $|E_1| = 2$. Is the exact supremum over all RMD instances (including $|E_1| \ge 3$) equal to $2$, strictly between $2$ and $3$, or unbounded in $n$ when $|E_1| \ge 3$?
3. **Worst-case local-optimum and Johnson-descent ratios in unrestricted two-machine flow shops.** In our tests at $n \in \{3, 4, 5\}$, no unrestricted insertion-local minimum exceeded the RMD supremum $(n^2 - n + 1)/(2n - 1)$ (for $n = 3$, $7/5$; $n = 4$, $13/7$; $n = 5$, $7/3$). Does $(n^2 - n + 1)/(2n - 1)$ remain the exact upper bound over all unrestricted $n$-job insertion-local minima, or can non-dominant machine interactions push the local-minimum ratio strictly higher (or push unrestricted Johnson best-insertion above $2$)?
4. **General $1 \mid \bar{d}_j \mid \sum C_j$ with arbitrary deadlines.** Under $\min a \ge \max b$, only two effective deadlines occur ($D_j = P$ for $j \in E$, and $D_j \le P - \min a$ for $j \notin E$). How does the insertion locality gap behave when arbitrary deadlines are allowed on a single machine?
