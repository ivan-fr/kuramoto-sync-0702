# Global Synchronization of Dense Kuramoto Networks at Connectivity `0.702`

[![CI](https://github.com/ivan-fr/kuramoto-sync-0702/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/kuramoto-sync-0702/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24942826.svg)](https://doi.org/10.5281/zenodo.24942826)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.00700-purple.svg)](https://hexagonmath.org/2612.00700)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Main Results:** For every finite simple graph $G = (V, E)$ on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \frac{702}{1000}(n - 1)$ (indeed, $\delta(G) + 1 \ge \frac{702}{1000}\,n$):

1. **Static landscape & flat-equilibrium exclusion ($\mu_c \le 0.702$, unconditionally verified in Lean 4.36.0):**
   - Every local minimum $\theta$ of the Kuramoto energy $E_G(\theta) = \sum_{\{u,v\} \in E}(1 - \cos(\theta_u - \theta_v))$ is fully synchronized ($\cos(\theta_u - \theta_v) = 1$ for all $u, v \in V$).
   - More strongly, every *flat equilibrium* ($\nabla E_G(\theta) = 0$, $\nabla^2 E_G(\theta) \succeq 0$) is a square state ($D_4(\theta) = 0$), so every equilibrium with $D_4(\theta) > 0$ is an ordinary strict saddle.
2. **Dynamical almost-global synchronization ($\mu_g \le 0.702$, formally proved in Lean 4.36.0 on the actual Kuramoto flow modulo classical Łojasiewicz 1963 & Fenichel 1971):**
   - Formalizes the full dynamical pipeline directly on `KuramotoODE.kuramotoFlow G`: global Picard–Lindelöf + Grönwall ODE flow, Vitali-covering null-set preservation, **unconditional** strict-saddle null-basin exclusion (no Panageas–Piliouras assumption), square-state structural normal form with uniform transverse spectral gap $\lambda_\perp \ge \frac{1}{100}\,n = 0.010\,n > 0$ and exact rigid energy $4 m_{\mathrm{adj}} \sin x_1 \sin x_2 \sin x_3$, complete 5-step proof of the 3D product-cubic saddle theorem for all 14 ellipsoid critical directions, exact integral-remainder reduced cubic center field, and shadowing null-set pullback.
   - Zero dependence on unrefereed preprints or Panageas–Piliouras; only classical **Łojasiewicz (1963)** and **Fenichel (1971)** appear as explicit hypotheses.

Together with O'Keeffe's $S_7$ lower bound $\mu_0 = 0.6929077\ldots$ (`arXiv:2610.21271`), this breaks the $0.01$ gap barrier for the first time and narrows both thresholds to
$$0.6929077\ldots \le \mu_c \le \mu_g \le \frac{702}{1000} = 0.702,$$
an open window of width $0.00909$ — a **$35.5\%$ gap reduction** over our prior $0.707$ record and a **$62.3\%$ gap reduction** over O'Keeffe's $0.717$ bound (`arXiv:2611.40684`, `arXiv:2612.02130`).

## Exact Scope of Formal Verification (Lean 4.36.0)

Every Lean theorem uses pure kernel checking (`decide +kernel`) with zero `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, or custom axioms (strictly `[propext, Classical.choice, Quot.sound]` across all 20 exported theorems):

| Result | Lean 4 Theorem(s) | Status |
|---|---|---|
| Static bound $\mu_c \le 0.702$ | `kuramoto_global_sync_702`, `kuramoto_global_sync_702_plus_one` | **Unconditional (Lean 4)** |
| Flat eq $\implies D_4 = 0$; $D_4 > 0 \implies$ strict saddle | `flat_eq_D4_zero_702`, `equilibrium_D4_pos_is_strict_saddle_702` | **Unconditional (Lean 4)** |
| Square-state structure, $\frac{1}{100}\,n = 0.010\,n$ gap, rigid energy $4 m_{\mathrm{adj}} \sin x_1 \sin x_2 \sin x_3$, $M \succ 0$, finiteness $\le 4^{n-1}$ | `unsync_flat_eq_square_dynamics_702`, `GlobalDynamics.square_state_signatures_finite` | **Unconditional (Lean 4)** |
| Companion $S_7$ algebraic enclosure $\mu_0 \in (0.692907706, 0.692907707)$ | `s7_threshold_enclosure_702` | **Unconditional (Lean 4)** |
| Global Kuramoto ODE flow & Lipschitz null-set pullback | `KuramotoODE.kuramotoFlow_add`, `kuramotoFlow_preimage_null` | **Unconditional (Lean 4)** |
| Strict saddles have Lebesgue-null global basin (no Panageas–Piliouras) | `StrictSaddleNull.strict_saddle_basin_measure_zero` | **Unconditional (Lean 4)** |
| Product-cubic saddles (all 5 steps, all 14 directions, any ellipsoid $W \succ 0$) | `ProductCubicSaddle.product_cubic_saddle_null_basin` | **Unconditional (Lean 4)** |
| Reduced 3D center ODE cubic expansion & shadowing null-set pullback | `CenterShadowing.reduced_center_field_blowUp`, `flat_square_class_basin_null` | **Unconditional (Lean 4)** (pullback takes Fenichel data) |
| Dynamical bound $\mu_g \le 0.702$ on actual `KuramotoODE.kuramotoFlow G` | `kuramoto_almost_global_sync_702` | **Lean 4.36.0 modulo classical Łojasiewicz (1963) & Fenichel (1971)** |

## Technical Highlights

1. **Far Region ($D_4 \in [\frac{1}{1000000}, 1]$):** Three-tier Fourier moment relaxation with $D_4$-lower-localized edge, complement, Hessian, degree, and diagonal blocks, introducing the sparse octic harmonic tier `sp8_H9` ($\mathcal{S}_m = \{-8, -5, \dots, 5, 8\}$, $H = 9$). Certifies complete gap-free infeasibility across 25 atomic $D_4$-strips using **69 exact integer-verified Farkas leaves** (25 leaves at $(4,5,4,7,8)$, 22 at $(5,7,5,8,8)$, and 22 at `sp8_H9`), with worst normalized margin $-1.3205 \times 10^{-12} < 0$.
2. **Near Region ($D_4 \in (0, \frac{1}{1000000}]$):** 4-case **Rational Pythagorean Rhombus** trial family $(a(t), b(t)) = (\frac{1 - 2t - t^2}{1 + t^2}, \frac{1 + 2t - t^2}{1 + t^2})$ satisfying $a^2 + b^2 = 2$ with zero square roots (core threshold $h = \frac{3}{50}$, cubic virial parameter $k = \frac{7}{5}$), strengthened by the exact **4-cut torque-degree inequality** `E_4cut` ($X_r(\mu - X_r) \le 2 X_s X_{s+1} + \varepsilon_{r,s}$):
   - **Case 0** ($\mathrm{diff} \in [0, \frac{1}{25}]$, $t = \frac{1}{100}$): $(\frac{9799}{10001}, \frac{10199}{10001})$, $6{,}574$ Main + $34{,}132$ Stray boxes, absorption $4 B' E' / S^* = 2.652\times$.
   - **Case 1** ($\mathrm{diff} \in [\frac{1}{25}, \frac{2}{25}]$, $t = \frac{1}{45}$): $(\frac{967}{1013}, \frac{1057}{1013})$, $2{,}306$ Main + $44{,}997$ Stray boxes, absorption $4 B' E' / S^* = 2.022\times$.
   - **Case 2** ($\mathrm{diff} \in [\frac{2}{25}, \frac{13}{100}]$, $t = \frac{1}{28}$): $(\frac{727}{785}, \frac{839}{785})$, $1{,}966$ Main + $34{,}280$ Stray boxes, absorption $4 B' E' / S^* = 1.232\times$.
   - **Case 3** ($\mathrm{diff} \in [\frac{13}{100}, 1]$, $t = \frac{1}{18}$): $(\frac{287}{325}, \frac{359}{325})$, $436$ Main + $22{,}080$ Stray boxes, absorption $4 B' E' / S^* = 1.418\times$.
   - Certified via **11,282 Main 3D boxes** (4,821 pruned directly by `E_4cut`) and **135,489 Stray 2D boxes (146,771 boxes total)**, verified inside the Lean 4.36.0 kernel using fixed-point `Int` arithmetic and `Nat.sqrt`.
3. **Structural Walls at $\mu = 0.700$:** The paper also documents the two exact structural walls encountered at $\mu = \frac{7}{10}$: (i) the **2-particle pseudomoment ceiling** in the Far Fourier relaxation, and (ii) the **sharp $\frac{7}{10}$ disconnected-corner spectral-gap wall**, where a $(7k - 1)$-regular blow-up graph on $n = 10k$ vertices with a disconnected corner clique $K_k \sqcup K_k$ attains exact zero transverse spectral gap ($\lambda_\perp = 0$), proving tightness of $\lambda_\perp \ge 5 n (\mu - \frac{7}{10})$.

## Repository Structure

- `lean/KuramotoSync/` — Modular Lean 4.36.0 + Mathlib formalization:
  - `TrigBounds.lean`, `Macrostate.lean`, `SquareStates.lean`, `OrderBounds.lean`, `LowerBound.lean`
  - `FarRelaxation.lean`, `CertFar/Far01.lean`..`Far20.lean` (69 exact Farkas leaves), `FarCover.lean`
  - `NearChecker.lean`, `NearBase.lean`, `NearMain.lean`, `NearStray.lean`, `CertNear/` (`Params.lean`, `Shard01.lean`..`Shard12.lean`, `Cases.lean`), `NearCover.lean`
  - `GlobalDynamics.lean`, `KuramotoODE.lean`, `StrictSaddleNull.lean`, `ProductCubicSaddle.lean`, `CenterShadowing.lean`
  - `MainTheorem.lean`, `CheckAxioms.lean`
- `verifier/` — Independent stdlib-only Python 3.12 exact `fractions.Fraction` verifier (`verify_702.py`, zero floats in any check, zero external dependencies), exact JSON certificates (`far_cover_702.json`, `near_cert_702.json`), and `SHA256SUMS`.
- `paper/` — Pure 7-bit ASCII LaTeX manuscript (`main.tex`), compiled cleanly in CI with Tectonic.

## Verification

### 1. Independent Stdlib-Only Exact Rational Verifier (~60 seconds)

```bash
sha256sum -c verifier/SHA256SUMS
python3 verifier/verify_702.py
```

### 2. Lean 4.36.0 Kernel Verification & Axiom Audit (20 Exported Theorems)

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## Author & Acknowledgments

- **Ivan Besevic** — Independent Researcher (`b.ivan.fr@gmail.com`, ORCID: `0009-0004-4124-1465`)
- The author acknowledges **Google Gemini Neon** for computational and formalization assistance.

## License

MIT License (see `LICENSE`).
