# PC-10886 · Certified wider-window and tighter 3D Ising conformal-bootstrap enclosure (Track 2, Block N2)

**Claim: improvement of the published record** for *Exact leading operator data of the three-dimensional Ising conformal theory* (3D Ising collection, Track 2 Certified Numerics, Block **N2** *Wider initial window*).

Under the single-correlator 3D Ising CFT spectrum assumptions of Reehorst (`arXiv:2610.20701`: unitary $\mathbb{Z}_2$-symmetric 3D CFT, single relevant $\mathbb{Z}_2$-odd scalar $\sigma$, at most one relevant $\mathbb{Z}_2$-even scalar, conserved stress tensor at $\Delta = 3$, and spin-$2$ gap $\Delta_{T'} \ge 11/2$):

1. **$16.89\times$ wider certified initial $\Delta_\sigma$ window (Block `N2`)**: Widens the assumed initial window from $[0.5050, 0.5405]$ (width $0.0355$) to
   $$\Delta_\sigma \in \left[\frac{1001}{2000},\, \frac{11}{10}\right] = [0.5005,\, 1.1000] \qquad (\text{width } 0.5995,\ 10\times \text{ closer to unitarity } \Delta_\sigma = \tfrac{1}{2}).$$
2. **$3.04\times$ smaller certified inner enclosure**: Using $61$ exact integer region functionals ($42$ at $\Lambda = 9, \kappa = 20$ and $19$ at $\Lambda = 11, \kappa = 24$), proves that $\sigma \times \sigma$ must contain a relevant $\mathbb{Z}_2$-even scalar $\varepsilon$ ($\lambda_{\sigma\sigma\varepsilon} \neq 0$) and encloses
   $$(\Delta_\sigma,\, \Delta_\varepsilon) \in \left(\frac{1019}{2000},\, \frac{263}{500}\right) \times \left(\frac{63}{50},\, \frac{37}{25}\right) = (0.5095,\, 0.5260) \times (1.2600,\, 1.4800),$$
   yielding $\eta \in \bigl(\frac{19}{1000}, \frac{13}{250}\bigr) = (0.019, 0.052)$ and $\nu \in \bigl(\frac{50}{87}, \frac{25}{38}\bigr) \approx (0.574713, 0.657895)$ ($3.04\times$ smaller area than `arXiv:2610.20701` and $2.63\times$ smaller area than `zenodo.25572019` Cor. 1.4).
3. **Closed-form analytic radial-coefficient bounds**: Formalizes the quadrant bound $1 \le b_s(\tau, L) \le 1 + s/2$ on $\{L \ge 0, \tau \ge 1\}$ in Lean 4 and proves the new sharp cleared-strip bound $0 < (2\tau - 1)b_s(\tau, 0) \le 1$ on $\tau \in (1/2, 1]$, eliminating all auxiliary computer-checked geometric-window certificates and proprietary CAS dependencies.

| File | Description |
| --- | --- |
| [`PROOF.md`](PROOF.md) | Complete, self-contained mathematical proof, comparison table, and bibliography |
| [`PC10886.lean`](PC10886.lean) | Lean 4 (v4.35.0 + Mathlib v4.35.0) formalization of $\mathbb{Z}[\sqrt{2}]$ sign decisions, 1D/2D/3D Bernstein positivity, half-line & two-cone diagonal compactifications, Theorems A & B, margined true-block positivity, crossing exclusion, unitarity decoupling, and pavement enclosure |
| [`verify_pc10886.py`](verify_pc10886.py) | Standalone 100% Python 3 standard-library exact $\mathbb{Q}(\sqrt{2})$ verifier checking pole/Casimir identities, closed-form truncation envelopes, all 61 tiles (3,024 Bernstein boxes across all spins and twists), and stratified rational 2D coverage |
| [`outputs/verification_output.txt`](outputs/verification_output.txt) | Deterministic reference output of `python3 -I -B verify_pc10886.py` |
| [`AI_TRAJECTORY.md`](AI_TRAJECTORY.md), [`trace/session_trace.jsonl`](trace/session_trace.jsonl) | Chronological UTC development timeline and redacted tool-event session trace |
| [`ISSUE_BODY.md`](ISSUE_BODY.md) | Formatted Physics Commons solution issue text (with block name `N2` in title) |

## Reproduce

From the repository root, using Python 3.10+ (standard library only) and Lean 4.35.0 with Mathlib v4.35.0:

```sh
set -eu
python3 -I -B verify_pc10886.py > /tmp/verify_pc10886.out
cmp outputs/verification_output.txt /tmp/verify_pc10886.out
cat /tmp/verify_pc10886.out
rm -f /tmp/verify_pc10886.out

# Optional: if no prebuilt Mathlib cache is set in MATHLIB_CACHE_DIR, fetch Mathlib cache once via:
# lake exe cache get
sh check_lean.sh
shasum -a 256 -c SHA256SUMS
```

The checksum manifest covers all distributed files except itself and `ISSUE_BODY.md`.
