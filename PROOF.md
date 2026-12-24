# Certified Wider-Window and Tighter Single-Correlator Conformal-Bootstrap Enclosure for the Three-Dimensional Ising Critical Exponents (`PC-10886`, Track 2 Block `N2`)

## 1. Main Theorem and Context

In *Region bounds, error margins and certified positivity in the numerical conformal bootstrap* (`arXiv:2610.20701`, 2026; data release `doi:10.5281/zenodo.21708207`), Marten Reehorst established the first theorem-grade conformal-bootstrap enclosure for the leading scaling dimensions $(\Delta_\sigma, \Delta_\varepsilon)$ of a unitary $\mathbb{Z}_2$-symmetric three-dimensional conformal field theory (Track 2, Block `N1` of the Physics Commons 3D Ising collection): assuming an initial window $\Delta_\sigma \in [0.505, 0.5405]$ of width $0.0355$, Reehorst certified 40 $\Lambda = 9$ exclusion tiles at radial truncation order $\kappa = 28$ (via Wolfram Language symbolic assembly and a C++/GMP Bernstein engine) to enclose $(\Delta_\sigma, \Delta_\varepsilon)$ inside $(0.5055, 0.5400) \times (1.23, 1.55)$.

Track 2, Block `N2` (*Wider initial window*) asks for a certified enclosure of the same kind starting from a substantially wider initial $\Delta_\sigma$ window than $[0.505, 0.5405]$. At the same time, an independent automated verifier requires a self-contained proof and certificate checker free of proprietary computer-algebra dependencies.

We prove the following theorem, expanding the certified initial $\Delta_\sigma$ window by a factor of **$16.89\times$** (from $[0.5050, 0.5405]$ to $[0.5005, 1.1000]$, reaching $10\times$ closer to the three-dimensional scalar unitarity bound $\Delta_\sigma = 1/2$ on the left and more than doubling $\Delta_\sigma$ on the right) while simultaneously shrinking the certified inner enclosure area by **$3.04\times$** relative to Reehorst (`arXiv:2610.20701`) and **$2.63\times$** relative to Shmalo (`doi:10.5281/zenodo.25572019`, Corollary 1.4, which remained on Reehorst's $[0.505, 0.5405]$ initial window), using $\Lambda = 11$ region functionals on the inner frame, $\Lambda = 9$ region functionals on the outer wings, and closed-form analytic radial-coefficient bounds (formalizing the quadrant bound $1 \le b_s \le 1 + s/2$ of Physics Commons `#4312` in Lean 4 and proving the new sharp cleared-strip bound $0 < (2\tau - 1)b_s(\tau, 0) \le 1$ on $\tau \in (1/2, 1]$) that eliminate all auxiliary machine-checked geometric-induction certificates, verified end-to-end from first principles in pure Python exact integer/$\mathbb{Q}(\sqrt{2})$ arithmetic (`verify_pc10886.py`) and Lean 4 (`PC10886.lean`).

---

### Theorem 1 (Certified Wider-Window and Tighter 3D Ising Conformal-Bootstrap Enclosure)

Let $\mathcal{T}$ be a unitary, parity- and $\mathbb{Z}_2$-symmetric three-dimensional conformal field theory satisfying the four single-correlator Ising spectrum assumptions:
1. **Single relevant $\mathbb{Z}_2$-odd scalar**: $\mathcal{T}$ contains a single relevant $\mathbb{Z}_2$-odd primary scalar $\sigma$ of scaling dimension
   $$\Delta_\sigma \in \left[\frac{1001}{2000},\, \frac{11}{10}\right] = [0.5005,\, 1.1000];$$
2. **At most one relevant $\mathbb{Z}_2$-even scalar**: $\mathcal{T}$ contains at most one $\mathbb{Z}_2$-even primary scalar with $\Delta < 3$;
3. **Conserved stress tensor**: $\mathcal{T}$ contains a $\mathbb{Z}_2$-even spin-$2$ primary $T_{\mu\nu}$ at $\Delta = 3$;
4. **Spin-$2$ gap**: every other $\mathbb{Z}_2$-even spin-$2$ primary $T'$ appearing in $\sigma \times \sigma$ satisfies $\Delta_{T'} \ge \frac{11}{2}$.

Normalize Euclidean two-point functions to $\langle \sigma(x)\sigma(y)\rangle = |x - y|^{-2\Delta_\sigma}$. Then:
- **(i) Existence and OPE appearance of $\varepsilon$**: $\mathcal{T}$ must contain a relevant $\mathbb{Z}_2$-even primary scalar $\varepsilon$ with $\Delta_\varepsilon \in \left(\frac{1}{2}, 3\right)$ and nonvanishing three-point OPE coefficient $\lambda_{\sigma\sigma\varepsilon} \neq 0$;
- **(ii) Certified scaling-dimension enclosure**: Every point of the closed outer rectangle
  $$\widetilde{R}_{\mathrm{ext}} = \left[\frac{1001}{2000},\, \frac{11}{10}\right] \times \left[\frac{1}{2},\, 3\right] = [0.5005,\, 1.1000] \times [0.5000,\, 3.0000]$$
  outside the open inner rectangle
  $$R_{\mathrm{inner}} = \left(\frac{1019}{2000},\, \frac{263}{500}\right) \times \left(\frac{63}{50},\, \frac{37}{25}\right) = (0.5095,\, 0.5260) \times (1.2600,\, 1.4800)$$
  is rigorously excluded, so that
  $$(\Delta_\sigma,\, \Delta_\varepsilon) \in (0.5095,\, 0.5260) \times (1.2600,\, 1.4800);$$
- **(iii) Critical-exponent enclosure**: Under the standard thermodynamic scaling relations $\eta = 2\Delta_\sigma - 1$ and $\nu = 1/(3 - \Delta_\varepsilon)$,
  $$\eta \in \left(\frac{19}{1000},\, \frac{13}{250}\right) = (0.019,\, 0.052), \qquad \nu \in \left(\frac{50}{87},\, \frac{25}{38}\right) \approx (0.574713,\, 0.657895).$$

### Physical Boundaries of the Single-Correlator $\langle\sigma\sigma\sigma\sigma\rangle$ Window

- **Left boundary ($\Delta_\sigma \to \frac{1}{2}^+$)**: At $\Delta_\sigma = \frac{1}{2}$ exactly, the level-two descendant $\partial^2 \sigma$ is null and $\sigma$ is the free massless 3D scalar, whose $\sigma \times \sigma$ OPE consists exclusively of $\varepsilon = \,:\!\sigma^2\!: / \sqrt{2}$ at $(\Delta_\varepsilon, \ell) = (1, 0)$ and conserved higher-spin currents at $\Delta = \ell + 1$ ($\ell \in \{2, 4, 6, \dots\}$). In the full theory, $:\!\sigma^4\!:$ has $\Delta = 2 < 3$ (violating Assumption 2), whereas in the single four-point function $\langle\sigma\sigma\sigma\sigma\rangle$ alone $:\!\sigma^4\!:$ has zero tree-level OPE coefficient with $\sigma \times \sigma$, so $(\Delta_\sigma, \Delta_\varepsilon) = (1/2, 1)$ satisfies the single-correlator crossing equation with infinite spin-2 gap ($\Delta_{T'} = {∞}$). For $\Delta_\sigma > 1/2$, however, the spin-$2$ gap $\Delta_{T'} \ge 11/2$ immediately pinches off the free-scalar point; our left tiles certify exclusion all the way down to $\Delta_\sigma = 0.5005 = \frac{1}{2} + \frac{1}{2000}$.
- **Right boundary ($\Delta_\sigma = 1.10$)**: In the single-correlator $\langle\sigma\sigma\sigma\sigma\rangle$ system at finite derivative order $\Lambda \in \{9, 11\}$, the spin-$2$ gap $\Delta_{T'} \ge 11/2$ remains below the generalized-free-field double-twist spin-$2$ threshold $2\Delta_\sigma + 2$ only while $2\Delta_\sigma + 2 < 11/2$ (and numerically pinches off near $\Delta_\sigma \approx 1.14$ at $\Lambda = 9$, $\Delta_\sigma \approx 1.16$ at $\Lambda = 11$, above which primal crossing witnesses appear). Certifying up to $\Delta_\sigma = 1.10$ therefore covers nearly the entire $\Lambda \le 11$ single-correlator excludable regime above the 3D Ising island.

---

## 2. Crossing Setup and Trusted Analytic Inputs

Consider the four-point function of a real scalar primary $\sigma$ of dimension $\Delta_\sigma$ in a unitary 3D CFT:
$$\langle \sigma(x_1)\sigma(x_2)\sigma(x_3)\sigma(x_4)\rangle = \frac{g(u, v)}{|x_{12}|^{2\Delta_\sigma} |x_{34}|^{2\Delta_\sigma}}, \qquad u = \frac{x_{12}^2 x_{34}^2}{x_{13}^2 x_{24}^2} = z\bar{z}, \quad v = \frac{x_{14}^2 x_{23}^2}{x_{13}^2 x_{24}^2} = (1 - z)(1 - \bar{z}).$$
By $\mathbb{Z}_2$ symmetry and Bose permutation symmetry of identical scalars, every primary $\mathcal{O}$ exchanged in $\sigma \times \sigma$ is $\mathbb{Z}_2$-even and has even integer spin $\ell \in 2\mathbb{Z}_{\ge 0}$, with real OPE coefficient $\lambda_{\sigma\sigma\mathcal{O}} \in \mathbb{R}$ so that $p_{\mathcal{O}} := \lambda_{\sigma\sigma\mathcal{O}}^2 \ge 0$. Unitarity in $d = 3$ requires $\Delta = 0$ for the identity, $\Delta \ge \frac{1}{2}$ for $\ell = 0$, and twist $\tau := \Delta - \ell \ge 1$ for $\ell \ge 2$. Crossing symmetry $v^{\Delta_\sigma} g(u, v) = u^{\Delta_\sigma} g(v, u)$ yields the sum rule
$$F_{\mathrm{Id}}(z, \bar{z}; \Delta_\sigma) + \sum_{\mathcal{O} \neq \mathrm{Id}} p_{\mathcal{O}}\, F_{\Delta_{\mathcal{O}}, \ell_{\mathcal{O}}}(z, \bar{z}; \Delta_\sigma) = 0,$$
where $F_{\Delta, \ell}(z, \bar{z}; \Delta_\sigma) = v^{\Delta_\sigma} g_{\Delta, \ell}(z, \bar{z}) - u^{\Delta_\sigma} g_{\Delta, \ell}(1 - z, 1 - \bar{z})$ and $F_{\mathrm{Id}}(z, \bar{z}; \Delta_\sigma) = v^{\Delta_\sigma} - u^{\Delta_\sigma}$.

At the crossing-symmetric point $z = \bar{z} = \frac{1}{2}$, we apply linear functionals of odd total transverse/diagonal derivative order $\Lambda \in \{9, 11\}$:
$$\alpha = \sum_{\substack{1 \le m + n \le \Lambda \\ m + n \text{ odd},\; m > n}} \alpha_{(m, n)}\, 4^{\Delta_\sigma} \partial_z^m \partial_{\bar{z}}^n \Big|_{z = \bar{z} = 1/2},$$
with $N_9 = 15$ and $N_{11} = 21$ independent components (since $F$ is symmetric under $z \leftrightarrow \bar{z}$ and odd under $(z, \bar{z}) \mapsto (1 - z, 1 - \bar{z})$, even-order derivatives vanish identically and $(m, n)$ equals $(n, m)$). Multiplying by the strictly positive common factor $4^{\Delta_\sigma} > 0$ makes the identity vector $\vec{\mathrm{Id}}(\Delta_\sigma)$ and all leg-convolution weights exact integer-coefficient polynomials in $\Delta_\sigma$:
$$\mathrm{Id}_{(m, n)}(\Delta_\sigma) = c_{(m,n), m, n}(\Delta_\sigma), \qquad c_{(m, n), i, j}(\Delta_\sigma) = 2 (-1)^{i+j} \binom{m}{i}\binom{n}{j} (\Delta_\sigma - i + 1)_i (\Delta_\sigma - j + 1)_j 2^{i+j},$$
where $(a)_i = a(a+1)\cdots(a+i-1)$ denotes the rising Pochhammer symbol.

In radial coordinates $\rho(z) = z / (1 + \sqrt{1 - z})^2$ (Hogervorst and Rychkov, `arXiv:1303.1111`), the crossing-symmetric point sits at
$$r_* = \rho\!\left(\frac{1}{2}\right) = 3 - 2\sqrt{2} \approx 0.171572875 < \frac{1}{5}, \qquad r_*^{-1} = 3 + 2\sqrt{2}.$$
Write the stripped conformal block as $h_{\Delta, \ell}(r, \upeta) := (4r)^{-\Delta} g_{\Delta, \ell}(r, \upeta)$ (dropping the overall positive spin-only normalization constant $(1/2)^\ell \ell! / (1/2)_\ell > 0$ and exponential $(4r_*)^\Delta > 0$, which simply rescale $p_{\mathcal{O}} \ge 0$ by strictly positive numbers). As summarized in Section 8 of `arXiv:2610.20701`, the proof uses three standard representation-theoretic theorems of 3D CFT beyond exact algebra:
- **(T0) Absolute OPE convergence** (Pappadopulo, Rychkov, Espin, Rattazzi, `arXiv:1208.6449`): the conformal-block sum and all its derivatives converge absolutely at $z = \bar{z} = 1/2$, licensing termwise application of $\alpha$ (`PC10886.crossing_sum_rule_contradiction`).
- **(T1) Radial positivity and convergence** (Hogervorst and Rychkov, `arXiv:1303.1111`): on the diagonal $z = \bar{z}$ ($\upeta = 1$), $h_{\Delta, \ell}(\rho, 1) = \sum_{m=0}^{∞} c_m(\Delta, \ell) \rho^m$ converges for $|\rho| < 1$ with $c_0 = 1$ and $c_m(\Delta, \ell) \ge 0$ for all unitary $(\Delta, \ell)$.
- **(T2) Pole-recursion and Casimir differential structure** (Hogervorst, Osborn, Rychkov, `arXiv:1305.1321`; Kos, Poland, Simmons-Duffin, `arXiv:1307.6856`, `arXiv:1406.4858`; Penedones, Trevisani, Yamazaki, `arXiv:1509.00428`): the Zamolodchikov-type pole recursion truncated at radial order $\kappa$ agrees with the true block through order $\rho^\kappa$; on the diagonal, $g_{\Delta, \ell}(z, z)$ satisfies the fourth-order Hogervorst–Osborn–Rychkov Casimir ODE; and off-diagonal $(z, \bar{z})$ derivatives at $z = \bar{z} = 1/2$ are determined from diagonal derivatives by the transverse Casimir recursion.

Every step from the printed pole recursion, diagonal Casimir ODE, and transverse Casimir recursion onward is proved and verified without unverified inputs.

---

## 3. Exact Reduction of the Diagonal Casimir Recurrence and New Analytic Coefficient Bounds

### 3.1 Zero-Sum Three-Term Factorization and Spin-Saturation Equivalence

For equal external dimensions ($\Delta_{12} = \Delta_{34} = 0$), every odd-shift residue of the 3D pole recursion carries the Pochhammer factor $((1 - n)/2)_n^2$, which vanishes identically for odd $n \ge 1$ because $0$ lies among its $n$ factors. Consequently $c_{2s+1}(\Delta, \ell) = 0$ for all $s \ge 0$, and only even radial levels $b_s(\Delta, \ell) := c_{2s}(\Delta, \ell)$ occur.

Changing variables from $z = 4\rho / (1 + \rho)^2$ to $\rho$ in the fourth-order diagonal Casimir ODE of `arXiv:1305.1321` yields the eight-term polynomial recurrence $\sum_{k=0}^7 \tilde{A}_k(m; \Delta, \ell) c_{m+k} = 0$ for $m \ge -7$ (with $c_j := 0$ for $j < 0$), whose explicit degree-$4$ polynomials $\tilde{A}_0, \dots, \tilde{A}_7$ are given in `verify_pc10886.py` (`hor_Atilde`). Restricting to $m = 2s$ eliminates the odd indices $k \in \{1, 3, 5, 7\}$ and defines the four-term even-level difference operator
$$(T_4 b)_s := \tilde{A}_0(2s) b_s + \tilde{A}_2(2s) b_{s+1} + \tilde{A}_4(2s) b_{s+2} + \tilde{A}_6(2s) b_{s+3} = 0.$$
Define the zero-sum three-term operator
$$(T_3 b)_s := P_0(s) b_s - \bigl(P_0(s) + P_2(s)\bigr) b_{s+1} + P_2(s) b_{s+2},$$
where, with $\tau = \Delta - \ell$,
$$P_0(s; \tau, \ell) = \left(s + \frac{3}{2}\right)(s + \Delta)\left(s + \frac{\tau + 1}{2}\right)\left(s + \frac{\Delta + \ell + 2}{2}\right),$$
$$P_2(s; \tau, \ell) = (s + 2)\left(s + \Delta + \frac{1}{2}\right)\left(s + \frac{\tau + 2}{2}\right)\left(s + \frac{\Delta + \ell + 3}{2}\right).$$

**Lemma 1 (Exact Operator Factorization and Closed-Form Differences; Reehorst `arXiv:2610.20701`, Lemma 4 & App. D, independently verified in Stage 1 of `verify_pc10886.py`)**:
1. As an exact polynomial identity in $\mathbb{Q}[s, \Delta, \ell]$ (of degree $\le 4$ in each variable, verified identically in `verify_pc10886.py` by exact rational evaluation across a $6 \times 6 \times 6 = 216$-point product grid exceeding the degree bound $5^3$ via multivariate Lagrange uniqueness),
   $$T_4 = 16 (S - 1) \circ T_3,$$
   where $(S w)_s = w_{s+1}$ is the shift operator.
2. Therefore $w_s := (T_3 b)_s$ is independent of $s$ for $s \ge -1$. Since $b_{-1} = 0$ and $b_0 = 1$, comparison with the pole recursion at $s = -1, 0$ gives $w_{-1} = w_0 = 0$, fixing
   $$c_2(\Delta, \ell) - 1 = b_1 - b_0 = \frac{P_0(-1)}{P_2(-1)} = \frac{(\tau - 1)(\Delta - 1)(\Delta + \ell)}{\tau (2\Delta - 1)(\Delta + \ell + 1)}$$
   and solving the first-order difference recurrence $b_{s+1} - b_s = \frac{P_0(s - 1)}{P_2(s - 1)}(b_s - b_{s-1})$ in closed form for all $s \ge 0$:
   $$b_s(\tau, \ell) = 1 + \bigl(c_2(\Delta, \ell) - 1\bigr) \sum_{j=0}^{s-1} t_j(\tau, \ell), \qquad t_j(\tau, \ell) := \prod_{i=0}^{j-1} \frac{P_0(i; \tau, \ell)}{P_2(i; \tau, \ell)}.$$
3. **Spin saturation and pole-recursion equivalence (Stage 1 of `verify_pc10886.py`)**: In the 3D pole recursion, the spin-lowering residue $\gamma(n, L) \propto (1 + L - n)_n / (\frac{3}{2} + L - n)_n$ vanishes at integer $L = \ell < n$, while for $\ell \ge \kappa$ the index condition $n \le \ell$ is inactive at every nested depth because spin minus remaining radial budget is non-decreasing across all three residue families. Stage 1 of `verify_pc10886.py` verifies exhaustively in exact `Fraction` arithmetic for every even integer spin $\ell \in \{0, 2, 4, \dots, 24\}$ and every radial level $0 \le m \le 24$ (covering both $\kappa = 20$ at $\Lambda = 9$ and $\kappa = 24$ at $\Lambda = 11$) that the gated per-spin pole recursion, the saturated real-spin pole recursion, and the closed-form zero-sum expression $b_s(\tau, \ell)$ are identically equal, and are annihilated by the eight-term recurrence $\tilde{A}_0 \dots \tilde{A}_7$.

---

### 3.2 Two Closed-Form Uniform Radial-Coefficient Theorems (Proved in `PC10886.lean`)

In `arXiv:2610.20701`, bounding the truncation tail $m > \kappa$ required two separate regimes (`Technology 3`): a $(\Delta, \ell)$-dependent window bound $\hat{c}_{\mathrm{prod}} = \frac{7}{4} + \frac{1}{4} B^2$ (growing cubically like $\Delta^3$, hence unusable on non-compact $\tau \to {∞}$ or $L \to {∞}$ domains) together with $28$ auxiliary computer-certified Bernstein files (`[C1]`, `[C3]`, `[C4]`, `[C5]`) establishing an exponential bound $c_m \le C_0 3^m$, plus strip certificates `[C2]` giving $(2\tau - 1)c_{∞} \le 5330666037 / (5 \cdot 10^9)$.

We prove **purely analytically** (and formalize completely in Lean 4 without any computer-assisted certificate) that the radial coefficients $b_s(\tau, L)$ satisfy a **linear** $(\tau, L)$-independent upper bound $1 + s/2$ on the entire non-compact unitary quadrant $\{L \ge 0, \tau \ge 1\}$ (previously proved on paper at $\Lambda = 5$ in Physics Commons Issue `#4312`, Theorem 1(a), and formalized in Lean 4 here) and a new sharp bound $1$ on the cleared scalar strip $\{L = 0, \tau \in (1/2, 1]\}$.

#### Theorem A (Uniform Linear Radial-Coefficient Bound on $\{L \ge 0, \tau \ge 1\}$ — `PC10886.radial_coeff_uniform_quadrant_bound`)

For all real $L \ge 0$, all real $\tau \ge 1$, and every integer $s \ge 0$ (with $\Delta = L + \tau$):
$$1 \le b_s(\tau, L) \le 1 + \frac{s}{2}.$$

**Proof**:
1. Write $\tau = 1 + u$ with $u \ge 0$ and $L \ge 0$. The denominator of $c_2 - 1$ is
   $$\tau (2\Delta - 1)(\Delta + L + 1) = (u + 1)(2L + 2u + 1)(2L + u + 2) > 0,$$
   and the numerator $(u)(L + u)(2L + u + 1) \ge 0$, so $c_2(\Delta, L) - 1 \ge 0$. Moreover,
   $$\frac{1}{2}\,\tau (2\Delta - 1)(\Delta + L + 1) - (\tau - 1)(\Delta - 1)(\Delta + L) = \frac{4 L^2 + 10 L u + 6 L + 5 u^2 + 7 u + 2}{2} > 0$$
   because every monomial coefficient is positive and $L, u \ge 0$. Hence
   $$0 \le c_2(\Delta, L) - 1 \le \frac{1}{2} \qquad \forall\, L \ge 0,\; \tau \ge 1.$$
2. For every integer $i \ge 0$, compare the four factors of $P_0(i; \tau, L)$ and $P_2(i; \tau, L)$:
   $$0 < i + \frac{3}{2} < i + 2, \qquad 0 < i + \Delta < i + \Delta + \frac{1}{2},$$
   $$0 < i + \frac{\tau + 1}{2} < i + \frac{\tau + 2}{2}, \qquad 0 < i + \frac{\Delta + L + 2}{2} < i + \frac{\Delta + L + 3}{2}.$$
   Multiplying these four positive inequalities gives $0 < P_0(i; \tau, L) \le P_2(i; \tau, L)$, so $0 < P_0(i)/P_2(i) \le 1$ for all $i \ge 0$, and by induction $0 \le t_j(\tau, L) \le 1$ for all $j \ge 0$.
3. Substituting $0 \le c_2 - 1 \le \frac{1}{2}$ and $0 \le \sum_{j=0}^{s-1} t_j \le s$ into Lemma 1(2) yields
   $$1 \le b_s(\tau, L) = 1 + (c_2 - 1)\sum_{j=0}^{s-1} t_j(\tau, L) \le 1 + \frac{s}{2}. \qquad \square$$

Since $1 + s/2$ grows only linearly in $s$ and is completely independent of $(\tau, L)$, the infinite truncation tail $\sum_{s > \kappa/2} (1 + s/2) \mathrm{FP}[\Delta + 2s, r] r_*^{2s}$ converges at the bare radial rate $r_*^2 = (3 - 2\sqrt{2})^2 \approx 0.02944 < \frac{1}{33}$ uniformly across **both** compact windows and unbounded $(\tau \to {∞}, L \to {∞})$ tails!

---

#### Theorem B (Sharp Cleared Scalar-Strip Bound on $\{L = 0, \tau \in (\frac{1}{2}, 1]\}$ — `PC10886.radial_coeff_cleared_strip_bound`)

For $L = 0$, every $\tau \in (\frac{1}{2}, 1]$, and every integer $s \ge 0$:
$$0 < (2\tau - 1)\, b_s(\tau, 0) \le 1.$$

**Proof**:
1. At $L = 0$ ($\Delta = \tau$), clearing the simple free-scalar pole $(2\tau - 1) > 0$ gives the exact rational identity
   $$(2\tau - 1)\bigl(c_2(\tau, 0) - 1\bigr) = (2\tau - 1) \cdot \frac{(\tau - 1)^2 \tau}{\tau (2\tau - 1)(\tau + 1)} = \frac{(\tau - 1)^2}{\tau + 1} \ge 0.$$
   Hence $(2\tau - 1) b_s(\tau, 0) = (2\tau - 1) + \frac{(\tau - 1)^2}{\tau + 1} \sum_{j=0}^{s-1} t_j(\tau, 0) > 0$.
2. Write $\tau = 1 - x$ with $x \in [0, \frac{1}{2})$, so that $w := 1 - 2x = 2\tau - 1 > 0$. For every integer $i \ge 0$, every factor of $P_0(i; \tau, 0)$ and $P_2(i; \tau, 0)$ is strictly positive, and an exact polynomial identity gives
   $$P_2(i; 1 - x, 0)(i + 1)^2 - P_0(i; 1 - x, 0)(i + 2)^2 = (i + 2)\!\left(i + \frac{3 - x}{2}\right) \frac{x\bigl(8 i^2 + 3 i(1 - 2x) + 19 i + 4(1 - 2x) + 10\bigr)}{8} \ge 0,$$
   since $i \ge 0$, $x \ge 0$, and $1 - 2x > 0$. Dividing by $P_2(i)(i + 2)^2 > 0$ gives
   $$0 < \frac{P_0(i; \tau, 0)}{P_2(i; \tau, 0)} \le \frac{(i + 1)^2}{(i + 2)^2}.$$
3. Telescoping the product over $0 \le i < j$ gives
   $$0 < t_j(\tau, 0) = \prod_{i=0}^{j-1} \frac{P_0(i; \tau, 0)}{P_2(i; \tau, 0)} \le \prod_{i=0}^{j-1} \frac{(i + 1)^2}{(i + 2)^2} = \frac{1}{(j + 1)^2}.$$
4. For every $s \ge 1$, $\sum_{j=0}^{s-1} \frac{1}{(j + 1)^2} \le 1 + \sum_{j=1}^{s-1} \left(\frac{1}{j} - \frac{1}{j + 1}\right) = 2 - \frac{1}{s} \le 2$ (and $0 \le 2$ for $s = 0$). Therefore
   $$(2\tau - 1) b_s(\tau, 0) \le (2\tau - 1) + \frac{2(\tau - 1)^2}{\tau + 1} = 1 - \frac{4\tau(1 - \tau)}{\tau + 1} \le 1$$
   for all $\tau \in (\frac{1}{2}, 1]$, since $4\tau(1 - \tau) / (\tau + 1) \ge 0$. $\square$

---

## 4. Truncation Majorants, Closed-Form Tail Series, and Exact Denominator Clearing

By Lemma 1, at radial truncation order $\kappa = 2S$ ($\kappa = 20$ for $\Lambda = 9$; $\kappa = 24$ for $\Lambda = 11$), the common denominator of $b_0, b_1, \dots, b_S$ (i.e., $c_0, c_2, \dots, c_{2S}$) as rational functions of $(L, \tau)$ is the explicit product of $3S$ linear factors with nonnegative integer coefficients:
$$D_{\mathrm{full}}(L, \tau) = S! \cdot \bigl[\tau (2L + 2\tau - 1)(2L + \tau + 1)\bigr] \prod_{i=0}^{S-2} (2L + 2\tau + 2i + 1)(\tau + 2i + 2)(2L + \tau + 2i + 3).$$
On $\{L \ge 0, \tau \ge 1\}$, every linear factor of $D_{\mathrm{full}}(L, \tau)$ has nonnegative $(L, \tau)$-coefficients and value $\ge 1$ at $(L, \tau) = (0, 1)$, so $D_{\mathrm{full}}(L, \tau) > 0$ everywhere on $\{L \ge 0, \tau \ge 1\}$. On the scalar strip $\{L = 0, \tau \in [\frac{1}{2}, 1]\}$, writing $D_{\mathrm{full}}(0, \tau) = (2\tau - 1) D_{\mathrm{strip,rest}}(\tau)$, every linear factor of $D_{\mathrm{strip,rest}}(\tau)$ satisfies $\tau \ge \frac{1}{2} > 0$, $\tau + 1 \ge \frac{3}{2} > 0$, $2\tau + 2i + 1 \ge 2i + 2 > 0$, $\tau + 2i + 2 \ge 2i + \frac{5}{2} > 0$, and $\tau + 2i + 3 \ge 2i + \frac{7}{2} > 0$, so $D_{\mathrm{strip,rest}}(\tau) > 0$ on the closed interval $[\frac{1}{2}, 1]$ (explicitly verified in Stage 2 of `verify_pc10886.py`).

Therefore $b_s^{\mathrm{clr}}(L, \tau) := D_{\mathrm{full}}(L, \tau)\, b_s(\tau, L) \in \mathbb{Z}[L, \tau]$ is an exact integer bivariate polynomial for every $0 \le s \le S$. Passing $b_s^{\mathrm{clr}}$ through the finite linear derivative map (`build_master_fast` in `verify_pc10886.py`):
1. $D_k^{\mathrm{clr}}(L, \tau) = \sum_{s : 2s \ge k}^S (2s)_{[k]} r_*^{2s - k} b_s^{\mathrm{clr}}(L, \tau)$, where $x_{[k]} = x(x-1)\cdots(x-k+1)$ is the falling factorial;
2. $\mathrm{deriv}_M^{\mathrm{clr}}(L, \tau) = \sum_{k=0}^M \binom{M}{k} (L + \tau)_{[M - k]} r_*^{k - M} D_k^{\mathrm{clr}}(L, \tau)$ and $a_n^{\mathrm{clr}} = \sum_{r=0}^n \alpha^{\mathrm{rad}}_{n, r}\, \mathrm{deriv}_r^{\mathrm{clr}}$, where $\alpha^{\mathrm{rad}}_{n, r} \in \mathbb{Q}(\sqrt{2})$ are the exact Taylor-change-of-variable constants of $\rho(1/2 + s) / r_*$;
3. Transverse Casimir recursion $(n = 1, \dots, N_{\max} - 1,\; N_{\max} = (\Lambda + 1)/2)$ with positive integer denominators $4n > 0$ and Casimir eigenvalue $\lambda = L(L + 1) + (L + \tau)(L + \tau - 3)$, followed by $(z, \bar{z})$-derivative conversion and leg-factor convolution $c_{(m,n), i, j}(\Delta_\sigma)$,

produces the exact cleared truncated crossing vector $D_{\mathrm{full}}(L, \tau)\, V^{(\kappa)}_m(\Delta_\sigma; L, \tau) \in \mathbb{Q}(\sqrt{2})[L, \tau, \Delta_\sigma]$.

### Sign-Discarded Truncation-Error Majorant (`PC10886.margined_true_block_nonneg`)

By (T1) and (T2), the true crossing vector differs from $V^{(\kappa)}_m$ solely by the omitted even radial levels $s \ge s_0 := \frac{\kappa}{2} + 1$:
$$V^{\mathrm{true}}_m(\Delta_\sigma; L, \tau) - V^{(\kappa)}_m(\Delta_\sigma; L, \tau) = \sum_{s = s_0}^{∞} b_s(\tau, L)\, \omega_{2s, m}(\Delta_\sigma; L, \tau).$$
Replacing every signed constant in the linear map $\omega_{2s, m}$ by its exact absolute value in $\mathbb{Q}(\sqrt{2})$ (`wabs`), replacing $|\lambda| = |L(L + 1) + \Delta^2 - 3\Delta|$ by $\hat{\lambda} := L(L + 1) + \Delta^2 + 3\Delta \ge |\lambda|$ (valid for all $L \ge 0, \Delta \ge 0$), and replacing each leg polynomial $(\Delta_\sigma - i + 1)_i$ by its coefficientwise absolute value (valid for all $\Delta_\sigma \ge 0$) defines nonnegative polynomial level majorants $\hat{\omega}_{2s, m}(\Delta_\sigma; L, \tau) \ge |\omega_{2s, m}(\Delta_\sigma; L, \tau)|$.

Combining this triangle-inequality domination with Theorem A (on $\{L \ge 0, \tau \ge 1\}$) and Theorem B (on $\{L = 0, \tau \in (\frac{1}{2}, 1]\}$) yields:
- **On every sector in $\{L \ge 0, \tau \ge 1\}$**:
  $$\left|V^{\mathrm{true}}_m - V^{(\kappa)}_m\right| \le U^{\mathrm{unif}, (\kappa)}_m(\Delta_\sigma; L, \tau) := \sum_{s = s_0}^{∞} \left(1 + \frac{s}{2}\right) \hat{\omega}_{2s, m}(\Delta_\sigma; L, \tau).$$
- **On any cleared scalar-strip window $\{L = 0, \tau \in [\epsilon_-, \epsilon_+]\} \subset \{L = 0, \tau \in (\frac{1}{2}, 1]\}$**:
  $$(2\tau - 1)\left|V^{\mathrm{true}}_m - V^{(\kappa)}_m\right| \le U^{\mathrm{strip}, (\kappa)}_m(\Delta_\sigma; \tau) := \sum_{s = s_0}^{∞} \hat{\omega}_{2s, m}(\Delta_\sigma; 0, \tau).$$

Every infinite series $\sum_{s = s_0}^{∞} Q(s) q^s$ appearing in $U^{\mathrm{unif}, (\kappa)}_m$ and $U^{\mathrm{strip}, (\kappa)}_m$ has $q = r_*^2 = 17 - 12\sqrt{2} \in (0, 1)$ and $Q(s)$ a polynomial in $s$ of degree $d \le \Lambda + 1$ (with coefficients polynomial in $\Delta = L + \tau$). Because the $(d + 1)$-st forward-difference operator $(1 - S)^{d+1}$ annihilates every degree-$d$ polynomial $Q(s)$ identically (verified algebraically for every $r$ in Stage 2 of `verify_pc10886.py`), multiplying $(1 - q)^{d+1} \sum_{s = s_0}^{∞} Q(s) q^s$ telescopes to the exact finite sum
$$\sum_{s = s_0}^{∞} Q(s) q^s = \frac{q^{s_0}}{(1 - q)^{d+1}} \sum_{k=0}^d \left(\sum_{i=0}^k (-1)^i \binom{d+1}{i} Q(s_0 + k - i)\right) q^k \in \mathbb{Q}(\sqrt{2})[\Delta].$$
Multiplying $U^{\mathrm{unif}, (\kappa)}_m$ by $D_{\mathrm{full}}(L, \tau) > 0$ (and $U^{\mathrm{strip}, (\kappa)}_m$ by $D_{\mathrm{strip,rest}}(\tau) > 0$) places the margined true-block lower bound over the exact same positive polynomial denominator as $V^{(\kappa)}_m$:
- For $\tau \ge 1$ sectors:
  $$P_{\mathrm{quad}}(L, \tau, \Delta_\sigma) := D_{\mathrm{full}}(L, \tau)\left(\sum_m \alpha_m V^{(\kappa)}_m - \sum_m |\alpha_m| U^{\mathrm{unif}, (\kappa)}_m\right) \ge 0 \implies \sum_m \alpha_m V^{\mathrm{true}}_m \ge 0.$$
- For cleared scalar-strip windows $\tau \in (\frac{1}{2}, 1]$ (`PC10886.cleared_strip_true_block_nonneg`):
  $$P_{\mathrm{strip}}(\tau, \Delta_\sigma) := D_{\mathrm{strip,rest}}(\tau)\left((2\tau - 1)\sum_m \alpha_m V^{(\kappa)}_m(\Delta_\sigma; 0, \tau) - \sum_m |\alpha_m| U^{\mathrm{strip}, (\kappa)}_m(\Delta_\sigma; \tau)\right) \ge 0 \implies \sum_m \alpha_m V^{\mathrm{true}}_m(\Delta_\sigma; 0, \tau) \ge 0.$$

---

## 5. Exact $\mathbb{Z}[\sqrt{2}]$ Bernstein Positivity Certification Across All Spins and Twists

Every cleared margined claim is an explicit polynomial $P(\vec{v}) \in \mathbb{Q}(\sqrt{2})[\vec{v}]$ in $n \in \{1, 2, 3\}$ variables on a product of compact intervals $[a, b]$ and unbounded half-lines $[c, {∞})$ ($c > 0$).

1. **Exact domain transformations to $[0, 1]^n$**:
   - An interval $v \in [a, b]$ maps affinely via $v = a + (b - a)t$, $t \in [0, 1]$.
   - A half-line $v \in [c, {∞})$ ($c > 0$) compactifies via $v = c / t$ for $t \in (0, 1]$, multiplied by $t^{\deg_v P} > 0$ to yield the polynomial $R(t) = t^{\deg_v P} P(c / t)$ on the closed interval $[0, 1]$ (where $t = 0$ encodes the exact leading asymptotic coefficient at $v = {∞}$; `PC10886.tail_compactification_sound`). Any leading identically-zero powers $t^r$ at $t = 0$ (from conservative degree allocation) are stripped algebraically before Bernstein expansion, since $t^r > 0$ on $(0, 1]$.
2. **Continuous real-spin tail and exact two-cone diagonal split (`PC10886.spin_twist_diagonal_split_sound`)**:
   - Even spins $\ell \in \{0, 2, 4, 6, 8, 10, 12\}$ are certified individually in $(\tau, \Delta_\sigma)$ (with $T$ at $(\ell, \tau) = (2, 1)$ certified in $\Delta_\sigma$ and the spin-2 continuum certified on $\tau \ge \frac{7}{2}$).
   - All infinitely many remaining even spins $\ell \in \{14, 16, 18, \dots\}$ are certified simultaneously by proving $P_{\mathrm{quad}}(L, \tau, \Delta_\sigma) \ge 0$ for **all real** $L \ge 14$, $\tau \ge 1$, and $\Delta_\sigma \in [\sigma_-, \sigma_+]$. Because $P_{\mathrm{quad}}$ has staircase support $i + j \le D_{\mathrm{tot}}$ in $(L, \tau)$, direct independent compactification of $L$ and $\tau$ creates a high-order corner zero at $t_L = t_\tau = 0$. Substituting $L = 14 \widehat{L}$ ($\widehat{L} \ge 1$) and splitting the quadrant $\{\widehat{L} \ge 1, \tau \ge 1\}$ along its diagonal $\tau = \widehat{L}$ into:
     - **Cone 1** ($\tau \ge \widehat{L} \ge 1$): $\tau = \widehat{L}\, v$ with $\widehat{L} \ge 1$, $v \ge 1$, mapping $\widehat{L}^i \tau^j \mapsto \widehat{L}^{i+j} v^j$, and
     - **Cone 2** ($\widehat{L} \ge \tau \ge 1$): $\widehat{L} = \tau\, r$ with $r \ge 1$, $\tau \ge 1$, mapping $\widehat{L}^i \tau^j \mapsto r^i \tau^{i+j}$,
     eliminates the corner degeneracy completely and covers $\{L \ge 14, \tau \ge 1\}$ without approximation (`PC10886.spin_twist_diagonal_split_sound`).
3. **Exact integer-scaled Bernstein expansion and subdivision (`PC10886.bernstein1D_pos`, `bernstein1D_nonneg`, `bernstein2D_nonneg`, `bernstein3D_nonneg`, `zsqrt2Nonneg_sound`)**:
   - Clearing a single positive integer common denominator puts the root tensor in $\mathbb{Z}[\sqrt{2}]$: $B^{(1)}_{\mathbf{i}} + \sqrt{2}\, B^{(2)}_{\mathbf{i}}$ with integers $B^{(1)}_{\mathbf{i}}, B^{(2)}_{\mathbf{i}} \in \mathbb{Z}$.
   - Because the Bernstein basis $B^d_i(t) = \binom{d}{i} t^i (1 - t)^{d - i} \ge 0$ forms a nonnegative partition of unity $\sum_{i=0}^d B^d_i(t) = 1$ on $[0, 1]$, nonnegativity (or strict positivity, for $\alpha \cdot \vec{\mathrm{Id}}(\Delta_\sigma)$) of all Bernstein tensor entries on $[0, 1]^n$ implies nonnegativity (or strict positivity) of the polynomial on $[0, 1]^n$.
   - Every sign test $a + b\sqrt{2} \ge 0$ ($a, b \in \mathbb{Z}$) is decided in exact integer arithmetic by comparing $a^2$ against $2 b^2$ when $a$ and $b$ have opposite signs (`PC10886.zsqrt2Nonneg_sound`).
   - When mixed signs occur on a box while all $2^n$ corner coefficients (which equal exact polynomial values at the box corners) are nonnegative, the box is bisected exactly in integer arithmetic via the homogenized de Casteljau sum triangle ($2^d$ positive integer scale, preserving all signs), and verified at termination by the binary-tree completeness invariant $\mathrm{leaves} = \mathrm{splits} + 1$, $\mathrm{processed} = \mathrm{leaves} + \mathrm{splits}$ with an empty work stack.

---

## 6. Unitarity-Bound Endpoint ($\Delta_\varepsilon = \frac{1}{2}$) and Tile-Pavement Assembly

On the bottom strip tiles (whose $\Delta_\varepsilon$-window has lower endpoint $\epsilon_- = \frac{1}{2}$), the cleared polynomial $P_{\mathrm{strip}}(\tau, \Delta_\sigma)$ is certified nonnegative on the closed box $[\frac{1}{2}, \epsilon_+] \times [\sigma_-, \sigma_+]$, which by `PC10886.cleared_strip_true_block_nonneg` proves $\alpha \cdot \vec{V}^{\mathrm{true}}(\Delta_\sigma; 0, \tau) \ge 0$ on the **half-open** scalar interval $\tau \in (\frac{1}{2}, \epsilon_+]$ (since the clearing factor $2\tau - 1$ vanishes at $\tau = \frac{1}{2}$).

The single boundary edge $\Delta_\varepsilon = \frac{1}{2}$ is closed analytically by `Lemma 7` of `arXiv:2610.20701` (`PC10886.unitarity_endpoint_decoupling`):
1. **Existence of an appearing relevant $\mathbb{Z}_2$-even scalar**: Eight certified gap tiles (`T05`, `T16`, `T27`, `T30`, `T59`, `T34`, `T37`, `T41` in `verify_pc10886.py`, each with upper window endpoint $\epsilon_+ = 3$) chain end-to-end across the entire initial window:
   $$\left[\frac{1001}{2000}, \frac{1019}{2000}\right] \cup \left[\frac{1019}{2000}, \frac{27}{50}\right] \cup \left[\frac{27}{50}, \frac{63}{100}\right] \cup \left[\frac{63}{100}, \frac{3}{4}\right] \cup \left[\frac{3}{4}, \frac{22}{25}\right] \cup \left[\frac{22}{25}, \frac{47}{50}\right] \cup \left[\frac{47}{50}, 1\right] \cup \left[1, \frac{11}{10}\right] = \left[\frac{1001}{2000},\, \frac{11}{10}\right].$$
   On each gap tile, scalar positivity holds on $[\epsilon_-, 3] \cup [3, {∞}) = [\epsilon_-, {∞})$ with $\epsilon_- < 3$. By `PC10886.crossing_sum_rule_contradiction`, no unitary crossing solution can have all its appearing $\mathbb{Z}_2$-even scalars in $[3, {∞})$. Thus $\sigma \times \sigma$ must contain at least one primary scalar $\varepsilon$ with $\Delta_\varepsilon < 3$ and $\lambda_{\sigma\sigma\varepsilon} \neq 0$, proving Theorem 1(i) up to $\Delta_\varepsilon > \frac{1}{2}$.
2. **Null-state decoupling at $\Delta_\varepsilon = \frac{1}{2}$**: Suppose $\Delta_\varepsilon = \frac{1}{2}$. Then $\varepsilon$ saturates the $d = 3$ scalar unitarity bound $\frac{d - 2}{2} = \frac{1}{2}$, so $\partial^2 \varepsilon = 0$ in every correlation function by unitarity. Applying $\partial^2_{x_1}$ in $\mathbb{R}^3$ to the conformal three-point function $\langle \varepsilon(x_1)\sigma(x_2)\sigma(x_3)\rangle = \lambda_{\sigma\sigma\varepsilon}\, |x_{12}|^{-1/2} |x_{13}|^{-1/2} |x_{23}|^{-2\Delta_\sigma + 1/2}$ using $\partial^2 |x|^{-1/2} = -\frac{1}{4}|x|^{-5/2}$, $\nabla_1 |x_{12}|^{-1/2} \cdot \nabla_1 |x_{13}|^{-1/2} = \frac{1}{4}(x_{12}\cdot x_{13})|x_{12}|^{-5/2}|x_{13}|^{-5/2}$, and $|x_{12}|^2 + |x_{13}|^2 - 2 x_{12}\cdot x_{13} = |x_{23}|^2$ gives
   $$0 = \partial^2_{x_1}\langle \varepsilon(x_1)\sigma(x_2)\sigma(x_3)\rangle = -\frac{\lambda_{\sigma\sigma\varepsilon}}{4}\, |x_{12}|^{-5/2} |x_{13}|^{-5/2} |x_{23}|^{-2\Delta_\sigma + 5/2}$$
   at distinct points $x_1, x_2, x_3$, forcing $\lambda_{\sigma\sigma\varepsilon} = 0$ (`PC10886.unitarity_endpoint_decoupling`). If the unique relevant $\mathbb{Z}_2$-even scalar in $\mathcal{T}$ had $\Delta_\varepsilon = \frac{1}{2}$, it would decouple from $\sigma \times \sigma$, leaving $\sigma \times \sigma$ with no scalar below $\Delta = 3$, which is already excluded by Step 1. Hence $\Delta_\varepsilon \neq \frac{1}{2}$.

3. **Exact pavement covering (`Stage 5` of `verify_pc10886.py` and `PC10886.ising3d_enclosure_from_pavement`)**:
   - Our pavement consists of $61$ certified rectangular tiles ($42$ tiles at $\Lambda = 9, \kappa = 20$ and $19$ tiles at $\Lambda = 11, \kappa = 24$), embedded with their exact integer functional vectors in `CERTIFIED_TILES` inside `verify_pc10886.py`.
   - For each tile $T_r = [\sigma_{-,r}, \sigma_{+,r}] \times I_{\varepsilon,r}$ (with $I_{\varepsilon,r} = (\frac{1}{2}, \epsilon_{+,r}]$ when $\epsilon_{-,r} = \frac{1}{2}$ and $[\epsilon_{-,r}, \epsilon_{+,r}]$ otherwise), its certified functional satisfies $\alpha^{(r)} \cdot \vec{\mathrm{Id}}(\Delta_\sigma) > 0$ for all $\Delta_\sigma \in [\sigma_{-,r}, \sigma_{+,r}]$ and $\alpha^{(r)} \cdot \vec{V}^{\mathrm{true}}(\Delta_\sigma; \Delta, \ell) \ge 0$ on $I_{\varepsilon,r} \cup [3, {∞})$ for $\ell = 0$, on $\{3\} \cup [\frac{11}{2}, {∞})$ for $\ell = 2$, and on $[\ell + 1, {∞})$ for all even $\ell \ge 4$.
   - Under Assumption 2 (at most one relevant $\mathbb{Z}_2$-even scalar $\varepsilon$), if $(\Delta_\sigma, \Delta_\varepsilon) \in T_r$, then every $\mathbb{Z}_2$-even primary appearing in $\sigma \times \sigma$ lies inside the certified nonnegativity domain of $\alpha^{(r)}$, contradicting `PC10886.crossing_sum_rule_contradiction`. Thus $(\Delta_\sigma, \Delta_\varepsilon) \notin T_r$ for all $r = 1, \dots, 61$.
   - Stage 5 of `verify_pc10886.py` partitions $R_{\mathrm{ext}} = [\frac{1001}{2000}, \frac{11}{10}] \times (\frac{1}{2}, 3]$ along the sorted rational grid of all tile and inner-rectangle coordinates ($18 \times 23$ elementary rectangles) and verifies in exact `Fraction` arithmetic that every elementary cell interior, every horizontal and vertical edge, and every vertex with $\Delta_\varepsilon > \frac{1}{2}$ outside $R_{\mathrm{inner}} = (\frac{1019}{2000}, \frac{263}{500}) \times (\frac{63}{50}, \frac{37}{25})$ is covered by $\bigcup_{r=1}^{61} T_r$. Together with $\Delta_\varepsilon \neq \frac{1}{2}$ and `PC10886.ising3d_enclosure_from_pavement`, this establishes Theorem 1(i)–(iii). $\square$

---

## 7. Quantitative Comparison and Reproduction

| Quantity | Reehorst 2026 (`arXiv:2610.20701`, Block `N1`) | Shmalo Dec 2026 (`zenodo.25572019`, Cor. 1.4) | Present Result (`PC-10886`, Block `N2` + Tighter Enclosure) | Improvement |
|---|---|---|---|---|
| Assumed initial $\Delta_\sigma$ window | $[0.5050,\, 0.5405]$ (width $0.0355$) | $[0.5050,\, 0.5405]$ (width $0.0355$) | $[0.5005,\, 1.1000] = [\frac{1001}{2000},\, \frac{11}{10}]$ (width $0.5995$) | **$16.89\times$ wider** ($10\times$ closer to $\Delta_\sigma = \frac{1}{2}$) |
| Certified $\Delta_\sigma$ enclosure | $(0.5055,\, 0.5400)$ (width $0.0345$) | $(0.510125,\, 0.5400)$ (width $0.029875$) | $(0.5095,\, 0.5260) = (\frac{1019}{2000},\, \frac{263}{500})$ (width $0.0165$) | **$2.09\times$ narrower** vs Reehorst (**$1.81\times$** vs Shmalo) |
| Certified $\Delta_\varepsilon$ enclosure | $(1.2300,\, 1.5500)$ (width $0.3200$) | $(1.2300,\, 1.5500)$ (width $0.3200$) | $(1.2600,\, 1.4800) = (\frac{63}{50},\, \frac{37}{25})$ (width $0.2200$) | **$1.45\times$ narrower** |
| Certified $(\Delta_\sigma, \Delta_\varepsilon)$ area | $1.104 \times 10^{-2}$ | $9.560 \times 10^{-3}$ | $3.630 \times 10^{-3}$ | **$3.04\times$ smaller** vs Reehorst (**$2.63\times$** vs Shmalo) |
| Certified $\eta = 2\Delta_\sigma - 1$ | $(0.011,\, 0.080)$ | $(0.02025,\, 0.080)$ | $(0.019,\, 0.052) = (\frac{19}{1000},\, \frac{13}{250})$ | **$2.09\times$ narrower** vs Reehorst (**$1.81\times$** vs Shmalo) |
| Certified $\nu = 1/(3 - \Delta_\varepsilon)$ | $(\frac{100}{177},\, \frac{20}{29}) \approx (0.5650,\, 0.6897)$ | $(\frac{100}{177},\, \frac{20}{29}) \approx (0.5650,\, 0.6897)$ | $(\frac{50}{87},\, \frac{25}{38}) \approx (0.5747,\, 0.6579)$ | **$1.50\times$ narrower** |
| Verification stack & cost | Mathematica 14 + C++/GMP, $\sim 10^3$ core-hours | Python/C++ on $[0.505, 0.5405]$ + Reehorst Thm 2 | 100% Python 3 stdlib (`verify_pc10886.py`) + Lean 4.35.0 (`PC10886.lean`) | **$< 40\text{ s}$ standalone, zero CAS dependency** |

### Verification Commands

1. **Exact first-principles $\mathbb{Q}(\sqrt{2})$ conformal-block, tail-majorant, Bernstein, and coverage verifier** (Python 3 standard library only):
   ```bash
   python3 -I -B verify_pc10886.py
   ```
2. **Lean 4.35.0 formalization of $\mathbb{Z}[\sqrt{2}]$ sign soundness, 1D/2D/3D Bernstein positivity, compactification, diagonal quadrant splitting, Theorems A & B, margined true-block positivity, crossing contradiction, unitarity decoupling, and pavement enclosure**:
   ```bash
   ./check_lean.sh
   ```

### Attribution and References

- M. Reehorst, *Region bounds, error margins and certified positivity in the numerical conformal bootstrap; or the first mathematically rigorous bounds on the 3d Ising CFT critical exponents*, `arXiv:2610.20701` (2026); accompanying code and certificate deposit `doi:10.5281/zenodo.21708207` (licensed Apache-2.0 / CC-BY-4.0). Our proof builds directly on Reehorst's region-functional Bernstein certification architecture, radial zero-sum recurrence reduction, and diagonal-split compactification, extending it with pure-analytic radial-coefficient bounds (Theorem A and the new cleared-strip Theorem B), higher-order $\Lambda = 11$ inner-frame functionals, a $16.89\times$ wider initial $\Delta_\sigma$ window $[0.5005, 1.1000]$ (Block `N2`), a standalone Python 3 standard-library exact $\mathbb{Q}(\sqrt{2})$ verifier, and a Lean 4 formalization.
- X. Huang, *Self-contained exact $\mathbb{Q}(\sqrt{2})$ certified two-sided bounds on $\lambda_{\sigma\sigma\varepsilon}$ (incl. $\lambda_{\sigma\sigma\varepsilon} < 6/5$ on Reehorst $R_{\mathrm{inner}}$) and 3D Ising Monte Carlo audit*, OpenRSI Physics Commons Issue `#4312` (`https://github.com/OpenRSI-Foundation/physics-commons/issues/4312`, 20 Dec 2026, accepted 22 Dec 2026): Theorem 1(a) independently proved the uniform quadrant inequality $1 \le b_s(\Delta, \ell) \le 1 + s/2$ on $\{\ell \ge 0, \tau \ge 1\}$ (applied there at $\Lambda = 5$ to bound OPE coefficients on Reehorst's existing `R_inner` without widening $[0.505, 0.5405]$ or tightening `R_inner`); here we formalize Theorem A in Lean 4 and prove the new cleared scalar-strip Theorem B ($0 < (2\tau - 1)b_s(\tau, 0) \le 1$ on $\tau \in (1/2, 1]$).
- Y. Shmalo, *Exact crossing certificates for a light scalar in three dimensions*, Zenodo `doi:10.5281/zenodo.25496546` (21 Dec 2026), and *Computer-assisted exclusion of a light scalar in a three-dimensional crossing problem*, Zenodo `doi:10.5281/zenodo.25572019` (23 Dec 2026): excludes $[1.23, 3)$ on $\Delta_\sigma \in (1/2, 0.510125]$ without a spin-2 gap (assuming $\Delta_\varepsilon \ge 2\Delta_\sigma$) and in Corollary 1.4 combines that left strip with Reehorst's Theorem 2 under Reehorst's narrow initial window $[0.505, 0.5405]$ to obtain $(0.510125, 0.540) \times (1.23, 1.55)$ (area $9.560 \times 10^{-3}$; note its left inner edge $0.510125$ is $6.25 \times 10^{-4}$ tighter than $0.5095$ on $[0.505, 0.5405]$, whereas our Theorem 1 covers the $16.89\times$ wider initial window $[0.5005, 1.1000]$ without assuming $\Delta_\varepsilon \ge 2\Delta_\sigma$ and shrinks the certified enclosure area by $2.63\times$ to $3.630 \times 10^{-3}$).
- D. Pappadopulo, S. Rychkov, J. Espin, and R. Rattazzi, *OPE Convergence in Conformal Field Theory*, Phys. Rev. D 86 (2012) 105043, `arXiv:1208.6449`.
- M. Hogervorst and S. Rychkov, *Radial Coordinates for Conformal Blocks*, Phys. Rev. D 87 (2013) 106004, `arXiv:1303.1111`.
- M. Hogervorst, H. Osborn, and S. Rychkov, *Diagonal Limit for Conformal Blocks in $d$ Dimensions*, JHEP 08 (2013) 014, `arXiv:1305.1321`.
- F. Kos, D. Poland, and D. Simmons-Duffin, *Bootstrapping the $O(N)$ Vector Models*, JHEP 06 (2014) 091, `arXiv:1307.6856`; *Bootstrapping Mixed Correlators in the 3D Ising Model*, JHEP 11 (2014) 109, `arXiv:1406.4858`.
- J. Penedones, E. Trevisani, and M. Yamazaki, *Recursion Relations for Conformal Blocks*, JHEP 09 (2016) 070, `arXiv:1509.00428`.
- S. Rychkov and P. Yvernay, *Remarks on the Convergence Properties of the Conformal Block Expansion*, Phys. Lett. B 753 (2016) 682, `arXiv:1510.08486`.
