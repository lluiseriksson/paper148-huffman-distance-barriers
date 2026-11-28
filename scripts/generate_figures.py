"""Generate 3 publication-grade 300-DPI figures for Paper 148."""

from __future__ import annotations

import itertools
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
import matplotlib as mpl

mpl.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def find_R0(K: int) -> float:
    lo, hi = 1.0, 3.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = mid**(2 * K) - mid**(2 * K - 1) - 4.0 * mid**K - mid + 1.0
        if val < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def I_e0(K: int, R: float) -> float:
    return (R**(K - 1) + R**(-(K - 1))) / (R**K + R**(-K))


def I_s2_mod(K: int, R: float, m: int = 1) -> float:
    X = R**(2 * K)
    R2 = R * R
    u = 1.0 - np.cos(2.0 * np.pi * m / K)
    A = X * (R2 - 2.0) - R2
    B = X + 2.0 * R2 - 1.0
    sq = ((X + 1.0)**2 * (R2 - 1.0)**2 - 2.0 * A * B * u) / (
        (X + 1.0)**2 * ((R2 - 1.0)**2 + 2.0 * R2 * u)
    )
    return float(np.sqrt(max(0.0, sq)))


def u_crit_at_R0(K: int) -> float:
    R0 = find_R0(K)
    y = R0**K
    Ie0 = I_e0(K, R0)
    X = y * y
    R2 = R0 * R0
    A = X * (R2 - 2.0) - R2
    B = X + 2.0 * R2 - 1.0
    return ((X + 1.0)**2 * (R2 - 1.0)**2 * (1.0 - Ie0**2)) / (
        2.0 * (A * B + Ie0**2 * (X + 1.0)**2 * R2)
    )


def exact_Is_dft(K: int, s: tuple[int, ...], R: float) -> complex:
    phi = np.exp(2j * np.pi / K)
    zeta = np.exp(2j * np.pi / (K + 1))
    tot = 0j
    for ell in range(K + 1):
        z = zeta**ell
        ah = 1.0 - (z**K + z**(-K)) / (R**K + R**(-K))
        ps = 1.0 + 0j
        for k, sk in enumerate(s):
            if sk == 1:
                ps *= (z - R * phi**k) / (R * (z - phi**k / R))
            elif sk == -1:
                ps *= R * (z - phi**k / R) / (z - R * phi**k)
        tot += ah * ps
    return tot / (K + 1)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    # Panel (a): Sharp K = 16 Crossover Refutation
    Ks = np.arange(2, 30, 2)
    ratios = np.array([u_crit_at_R0(int(K)) / (1.0 - np.cos(2.0 * np.pi / K)) for K in Ks])

    ax1.axvspan(1.2, 15.0, color="#e8f2fc", alpha=0.65, label=r"Conjecture holds ($K \leq 14$)")
    ax1.axvspan(15.0, 29.0, color="#fdebe8", alpha=0.65, label=r"Dipole refutes ($K \geq 16$)")
    ax1.axhline(1.0, color="#333333", linestyle="--", linewidth=1.1, label="Threshold = 1")

    sub_mask = (Ks >= 4) & (Ks <= 14)
    sup_mask = Ks >= 16
    ax1.plot(Ks, ratios, color="#555555", linewidth=1.2, zorder=2)
    ax1.scatter(Ks[Ks == 2], ratios[Ks == 2], color="#2a7b4c", s=65, zorder=4, marker="D",
                label=r"$K=2$ exact tie ($\mathbf{s}_2 = \mathbf{s}_a$)")
    ax1.scatter(Ks[sub_mask], ratios[sub_mask], color="#1f6feb", s=55, zorder=4)
    ax1.scatter(Ks[sup_mask], ratios[sup_mask], color="#d93829", s=55, zorder=4)

    ax1.annotate(f"$K=14$\nratio = {ratios[Ks==14][0]:.4f} < 1",
                 xy=(14, ratios[Ks == 14][0]), xytext=(8.2, 1.07),
                 arrowprops=dict(arrowstyle="->", color="#1f6feb", lw=1.0),
                 fontsize=8.5, color="#124ca6", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#1f6feb", alpha=0.9))
    ax1.annotate(f"$K=16$\nratio = {ratios[Ks==16][0]:.4f} > 1",
                 xy=(16, ratios[Ks == 16][0]), xytext=(17.5, 0.86),
                 arrowprops=dict(arrowstyle="->", color="#d93829", lw=1.0),
                 fontsize=8.5, color="#a62015", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#d93829", alpha=0.9))

    ax1.set_xlim(1.2, 29.0)
    ax1.set_ylim(0.62, 1.33)
    ax1.set_xticks(Ks)
    ax1.set_xlabel("Even parameter $K$")
    ax1.set_ylabel(r"Ratio $u_{\mathrm{crit}}(R_0) \,/\, (1 - \cos(2\pi/K))$")
    ax1.set_title(r"(a) Sharp $K = 16$ Phase Transition at $R_0(K)$")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax1.grid(alpha=0.25, linestyle=":")

    # Panel (b): Universal O(1/K) Minimax Ceiling
    K_vals = np.array([2, 3, 4, 5, 6, 8, 10, 14, 16, 20, 28, 40, 60, 100, 160, 250])
    K_d2_max = []
    for K in K_vals:
        xs = np.linspace(1.0, 5.5, 900)
        vals = [min(2.0 * (1.0 - I_e0(int(K), float(np.exp(x / K)))),
                    2.0 * (1.0 - I_s2_mod(int(K), float(np.exp(x / K)), 1))) for x in xs]
        K_d2_max.append(K * max(vals))
    K_d2_max = np.array(K_d2_max)

    # Exact root x_* > pi of (x^2 - pi^2)*sinh(2x) = 2x*(x^2 + pi^2)
    x_lo, x_hi = 3.15, 3.35
    for _ in range(80):
        xm = 0.5 * (x_lo + x_hi)
        if (xm**2 - np.pi**2) * np.sinh(2.0 * xm) - 2.0 * xm * (xm**2 + np.pi**2) < 0.0:
            x_lo = xm
        else:
            x_hi = xm
    x_star = 0.5 * (x_lo + x_hi)
    asymp = 4.0 * np.pi**2 * x_star * np.tanh(x_star) / (x_star**2 + np.pi**2)

    ax2.semilogx(K_vals, K_d2_max, "o-", color="#1f6feb", markersize=4.5, linewidth=1.8,
                 label=r"$K \cdot \sup_{R>1} \min(d^2_{\mathbf{e}_0}, d^2_{\mathbf{s}_2})$")
    ax2.axhline(2.0 * np.pi, color="#d93829", linestyle="--", linewidth=1.4,
                label=r"Universal ceiling $2\pi \approx 6.2832$")
    ax2.axhline(asymp, color="#2a7b4c", linestyle=":", linewidth=1.6,
                label=rf"Exact asymptote $C_* = f_2(x_*) \approx {asymp:.4f}$")
    ax2.set_xlabel("$K$ (log scale)")
    ax2.set_ylabel(r"Normalized ceiling $K \cdot d_{\min}^2(R) / E$")
    ax2.set_title(r"(b) Universal $O(1/K)$ Minimax Distance Ceiling")
    ax2.set_ylim(1.8, 6.85)
    ax2.grid(alpha=0.25, which="both", linestyle=":")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Inset: Asymptotic scaled profiles vs x = K log R
    ax_in = ax2.inset_axes([0.42, 0.27, 0.54, 0.40])
    x_grid = np.linspace(0.2, 6.5, 300)
    f_e0 = 2.0 * x_grid * np.tanh(x_grid)
    f_s2 = 4.0 * np.pi**2 * x_grid * np.tanh(x_grid) / (x_grid**2 + np.pi**2)
    ax_in.plot(x_grid, f_e0, color="#7b3294", lw=1.3, label=r"$f_1(x)=2x\tanh x$ ($\mathbf{e}_0$)")
    ax_in.plot(x_grid, f_s2, color="#e66101", lw=1.3, label=r"$f_2(x)=\frac{4\pi^2 x\tanh x}{x^2+\pi^2}$ ($\mathbf{s}_2$)")
    ax_in.axvline(x_star, color="#2a7b4c", lw=0.9, ls=":")
    ax_in.scatter([x_star], [asymp], color="#2a7b4c", s=22, zorder=5)
    ax_in.text(x_star + 0.16, 1.3, rf"$x_* \approx {x_star:.3f}$", fontsize=7.5, color="#1d5b36")
    ax_in.set_ylim(0, 10.8)
    ax_in.set_xlim(0.2, 6.5)
    ax_in.set_xlabel(r"$x = K \log R$", fontsize=8)
    ax_in.tick_params(labelsize=7.5)
    ax_in.legend(loc="upper left", fontsize=6.6, frameon=True)

    fig.tight_layout(pad=1.5)
    fig.savefig(OUT_DIR / "fig1_dipole_crossover_and_ceiling.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    # Panel (a): K = 4 uniform-sign Hamming-weight collapse + inset distinct count reduction
    Rs = np.linspace(1.01, 3.0, 200)
    colors_w = ["#1f6feb", "#e66101", "#2a7b4c", "#8c564b"]
    labels_w = [
        r"$w=1$: $\mathbf{e}_0$ (4 patterns)",
        r"$w=2$: $(-1,-1,0,0) \equiv (-1,0,-1,0)$",
        r"$w=3$: weight-3 (4 patterns)",
        r"$w=4$: $\mathbf{1}_4$ (1 pattern)",
    ]
    for w, col, lab in zip([1, 2, 3, 4], colors_w, labels_w):
        vals = [(r**(4 - w) + r**(-(4 - w))) / (r**4 + r**(-4)) for r in Rs]
        ax1.plot(Rs, vals, color=col, linewidth=2.0, label=lab)
    # Mark colliding discrete DFT points on w=2
    R_pts = np.array([1.25, 1.5, 2.2, 2.7])
    pts1 = [np.real(exact_Is_dft(4, (-1, -1, 0, 0), float(r))) for r in R_pts]
    pts2 = [np.real(exact_Is_dft(4, (-1, 0, -1, 0), float(r))) for r in R_pts]
    ax1.scatter(R_pts, pts1, marker="o", s=45, color="#e66101", zorder=5, label=None)
    ax1.scatter(R_pts, pts2, marker="x", s=55, color="#111111", zorder=6, label="DFT check: non-dihedral collision")

    ax1.set_xlabel("Radius $R$")
    ax1.set_ylabel(r"Inner product $I_{\mathbf{s}}(R) / E$")
    ax1.set_title(r"(a) Universal Uniform-Sign Collapse ($K = 4$)")
    ax1.set_xlim(1.0, 3.0)
    ax1.set_ylim(-0.02, 1.06)
    ax1.grid(alpha=0.25, linestyle=":")
    ax1.legend(loc="lower left", fontsize=7.6, frameon=True, framealpha=0.95)

    # Inset in upper-right clear region (above w=1 curve for R >= 1.9)
    ax_in = ax1.inset_axes([0.52, 0.56, 0.45, 0.39])
    Ks_bar = np.array([3, 4, 5, 6])
    naive = np.array([13, 40, 121, 364])
    orbits = np.array([5, 12, 21, 51])
    exact_d = np.array([5, 11, 19, 44])
    w_b = 0.26
    ax_in.bar(Ks_bar - w_b, naive, width=w_b, color="#bbbbbb", label=r"$(3^K-1)/2$")
    ax_in.bar(Ks_bar, orbits, width=w_b, color="#6baed6", label=r"$D_K \times \mathbb{Z}_2$")
    ax_in.bar(Ks_bar + w_b, exact_d, width=w_b, color="#d93829", label="Exact distinct")
    ax_in.set_yscale("log")
    ax_in.set_xticks(Ks_bar)
    ax_in.set_xlabel("$K$", fontsize=8, labelpad=1)
    ax_in.tick_params(labelsize=7.5)
    ax_in.legend(loc="upper left", fontsize=6.5, frameon=True)

    # Panel (b): Odd-K Large-R Decay Dichotomy (K = 3, 5, 7, 9)
    R_big = np.logspace(np.log10(2.0), np.log10(16.0), 120)
    curves = [
        (3, (1, -1, 0), r"$K=3$ (prime): $\Theta(R^{-2})$, coeff $6$", "#1f6feb", "-"),
        (5, (-1, 0, 1, -1, 1), r"$K=5$ (prime, twin-dipole): $2(5-2\sqrt{5})R^{-2}$", "#e66101", "-"),
        (7, (-1, 0, 0, 1, -1, 0, 1), r"$K=7$ (prime, twin-dipole): $0.2983 R^{-2}$", "#7b3294", "-"),
        (9, (1, -1, 0, 0, 0, 0, 0, 0, 0), r"$K=9$ dipole: $\Theta(R^{-2})$", "#2a7b4c", "--"),
        (9, (1, -1, 0, 1, -1, 0, 1, -1, 0), r"$K=9$ (composite, period-3): $\Theta(R^{-6})$", "#d93829", "-"),
    ]
    for K_val, pat, lab, col, ls in curves:
        d2_vals = [2.0 * (1.0 - abs(exact_Is_dft(K_val, pat, float(r)))) for r in R_big]
        ax2.loglog(R_big, d2_vals, linestyle=ls, color=col, linewidth=1.9, label=lab)

    ax2.annotate(r"Slope $-2$ (all primes $p$)", xy=(7.5, 2.0 * (5.0 - 2.0 * np.sqrt(5)) / 56.25),
                 xytext=(5.2, 0.16), arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9),
                 fontsize=8.5, color="#333333")
    ax2.annotate(r"Slope $-6$ ($K=9$, $K/p_{\min}=3$)", xy=(9.0, 6.0 / (9.0**6)),
                 xytext=(5.8, 3.0e-4), arrowprops=dict(arrowstyle="->", color="#d93829", lw=1.0),
                 fontsize=8.5, color="#a62015", fontweight="bold")

    ax2.set_xlabel("Radius $R$ (log scale)")
    ax2.set_ylabel(r"Normalized distance $d_{\mathbf{s}}^2(R) / E$ (log scale)")
    ax2.set_title(r"(b) Odd-$K$ Prime vs. Composite Large-$R$ Decay Dichotomy")
    ax2.set_ylim(1e-7, 2.5)
    ax2.grid(alpha=0.25, which="both", linestyle=":")
    ax2.legend(loc="lower left", fontsize=7.8, frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.5)
    fig.savefig(OUT_DIR / "fig2_uniform_collapse_and_odd_k_dichotomy.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    # Panel (a): Global Minimax Distance for K = 2, 3, 4
    Rs = np.linspace(1.01, 4.2, 350)

    def all_reps(K: int) -> list[tuple[int, ...]]:
        seen = set()
        reps = []
        for s in itertools.product((-1, 0, 1), repeat=K):
            if all(v == 0 for v in s):
                continue
            orb = []
            for sg in (1, -1):
                ss = tuple(sg * v for v in s)
                for rot in range(K):
                    r1 = tuple(ss[(i - rot) % K] for i in range(K))
                    r2 = tuple(r1[(K - i) % K] for i in range(K))
                    orb.append(r1)
                    orb.append(r2)
            c = min(orb)
            if c not in seen:
                seen.add(c)
                reps.append(c)
        return reps

    for K_val, col, lab_star, R_star, d2_star in [
        (2, "#1f6feb", r"$K=2$: $R_*=\varphi^2\approx 2.618$, $d^2=8/7$", (3 + np.sqrt(5)) / 2, 8.0 / 7.0),
        (3, "#2a7b4c", r"$K=3$: $R_*\approx 2.234$, $d^2\approx 1.076$", 2.23433946, 1.0763884),
        (4, "#d93829", r"$K=4$: $R_0=\rho^2\approx 1.755$, $d^2\approx 0.834$", find_R0(4), 0.8342588),
    ]:
        reps = all_reps(K_val)
        d2_min = [min(2.0 * (1.0 - abs(exact_Is_dft(K_val, s, float(r)))) for s in reps) for r in Rs]
        ax1.plot(Rs, d2_min, color=col, linewidth=2.0, label=lab_star)
        ax1.scatter([R_star], [d2_star], color=col, s=60, zorder=5, edgecolor="white", linewidth=1.0)
        ax1.vlines(R_star, 0.0, d2_star, color=col, linestyle=":", alpha=0.6, linewidth=1.1)

    ax1.set_xlabel("Radius $R$")
    ax1.set_ylabel(r"Global phase-invariant $d_{\min}^2(R) / E$")
    ax1.set_title(r"(a) Exact Global Minimax Radii for $K = 2, 3, 4$")
    ax1.set_xlim(1.0, 4.2)
    ax1.set_ylim(0.0, 1.32)
    ax1.grid(alpha=0.25, linestyle=":")
    ax1.legend(loc="upper right", fontsize=8.2, frameon=True, framealpha=0.92)

    # Panel (b): Unphased vs Phase-Invariant Distance Separation (K = 4)
    R_sep = np.linspace(1.01, 6.0, 300)
    # Anti-palindromic s = (-1, 0, 0, 1)
    re_anti = 2.0 * R_sep**4 / (R_sep**8 + 1.0)
    im_anti = -(R_sep**8 - 2.0 * R_sep**6 + 2.0 * R_sep**2 - 1.0) / (R_sep**8 + 1.0)
    mod_anti = np.sqrt(re_anti**2 + im_anti**2)
    d2_unph_anti = 2.0 * (1.0 - re_anti)
    d2_inv_anti = 2.0 * (1.0 - mod_anti)

    # Palindromic s = (-1, 0, 1, 0) (Im = 0, real)
    re_pal = -(R_sep**8 - 4.0 * R_sep**6 + 4.0 * R_sep**4 - 4.0 * R_sep**2 + 1.0) / (R_sep**8 + 1.0)
    d2_unph_pal = 2.0 * (1.0 - re_pal)
    d2_inv_pal = 2.0 * (1.0 - np.abs(re_pal))

    ax2.plot(R_sep, d2_unph_anti, color="#d93829", linewidth=2.1,
             label=r"Anti-palindromic $(-1,0,0,1)$: unphased $2(1-\operatorname{Re}I)$")
    ax2.plot(R_sep, d2_inv_anti, color="#1f6feb", linewidth=2.1,
             label=r"Anti-palindromic $(-1,0,0,1)$: phase-inv. $2(1-|I|)$")
    ax2.plot(R_sep, d2_unph_pal, color="#8c564b", linestyle="--", linewidth=1.4,
             label=r"Palindromic $(-1,0,1,0)$: unphased ($\operatorname{Im}I = 0$)")
    ax2.plot(R_sep, d2_inv_pal, color="#2a7b4c", linestyle=":", linewidth=1.6,
             label=r"Palindromic $(-1,0,1,0)$: phase-inv. $2(1-|I|)$")

    # Annotate separation at R = 4
    r4_u = 2.0 * (1.0 - 512.0 / 65537.0)
    r4_i = 2.0 * (1.0 - np.sqrt(512.0**2 + 57375.0**2) / 65537.0)
    ax2.annotate("", xy=(4.0, r4_u), xytext=(4.0, r4_i),
                 arrowprops=dict(arrowstyle="<->", color="#222222", lw=1.2))
    ax2.text(4.12, 0.95, f"$R=4$:\n$>7.96\\times$ gap", fontsize=8.5, color="#222222", fontweight="bold")

    ax2.set_xlabel("Radius $R$")
    ax2.set_ylabel(r"Normalized squared distance $d^2 / E$")
    ax2.set_title(r"(b) Unphased vs. Phase-Invariant Separation ($K = 4$)")
    ax2.set_xlim(1.0, 6.0)
    ax2.set_ylim(-0.05, 4.95)
    ax2.grid(alpha=0.25, linestyle=":")
    ax2.legend(loc="upper left", fontsize=7.8, frameon=True, framealpha=0.94)

    fig.tight_layout(pad=1.5)
    fig.savefig(OUT_DIR / "fig3_global_minimax_and_phase_separation.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 figures successfully in", OUT_DIR)
