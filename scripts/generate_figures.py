#!/usr/bin/env python3
r"""
Generate 3 publication-grade 300-DPI figures for Paper 121:
  fig1_choi_phase_diagram_2copy.png        — (a, b) phase diagram of Phi[a, b, 0]^{\otimes 2}
  fig2_dag_torus_and_threshold_staircase.png — Directed torus G_{3,2} optimal DAG S_2 & exact n=1..4 DAG staircase a_*(n) -> 2
  fig3_fourier_ncopy_collapse_and_interior.png — Exact n-copy Fourier collapse contours n_F(a, b) & interior c > 0 2-copy failure band

Author: Lluis Eriksson
Standard: AIRR-FOUNDER-1.0 (CC-BY-4.0)
"""

from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import FancyArrowPatch, Patch


OUT = Path(__file__).resolve().parents[1] / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.6,
    "axes.labelsize": 10,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def b_fourier_2copy(a: np.ndarray) -> np.ndarray:
    """Exact 2-copy Fourier boundary b_F(a) = (2-a)*(2a^2+1+sqrt(3(4a^2-1))) / (2(a^2-1))."""
    return (2.0 - a) * (2.0 * a**2 + 1.0 + np.sqrt(3.0 * (4.0 * a**2 - 1.0))) / (2.0 * (a**2 - 1.0))


def b_fourier_ncopy(a: float, n: int) -> float:
    """Exact numerical root of a^(2/(n-1))*(a+b-2)^2 = b^2 + (2-a)b + (2-a)^2 for a in (1, 2)."""
    alpha = a ** (2.0 / (n - 1))
    u = 2.0 - a
    A = alpha - 1.0
    B = -(2.0 * alpha + 1.0) * u
    C = (alpha - 1.0) * u * u
    disc = B * B - 4.0 * A * C
    return (-B + math.sqrt(max(disc, 0.0))) / (2.0 * A)


def make_fig1() -> None:
    fig, ax = plt.subplots(figsize=(7.4, 4.9))

    a_star_2 = 1.712984870096597
    b_max = 8.0

    # Shade non-1-copy positive: a < 1 OR a + b < 2
    ax.fill_between([0.75, 1.0], 0, b_max, color="#e8eaed", alpha=0.95, zorder=1)
    a_1to2 = np.linspace(1.0, 2.0, 300)
    ax.fill_between(a_1to2, 0, 2.0 - a_1to2, color="#e8eaed", alpha=0.95, zorder=1)

    # Shade CP region: a >= 2
    ax.fill_between([2.0, 2.16], 0, b_max, color="#d4edda", alpha=0.92, zorder=1)

    # Shade 2-copy DAG obstruction (Theorem 2): 1 <= a < a_*(2)
    a_dag = np.linspace(1.0, a_star_2, 400)
    ax.fill_between(a_dag, 2.0 - a_dag, b_max, color="#f8d7da", alpha=0.75, zorder=2)

    # Shade 2-copy Fourier obstruction (Theorem 3): a in (1, 2), 2 - a <= b < b_F(a)
    a_f = np.linspace(1.005, 1.999, 600)
    bf = np.minimum(b_fourier_2copy(a_f), b_max)
    ax.fill_between(a_f, 2.0 - a_f, bf, color="#cfe2ff", alpha=0.68, zorder=3)

    # Shade overlap region (both DAG & Fourier certify failure)
    a_ov = np.linspace(1.005, a_star_2, 400)
    bf_ov = np.minimum(b_fourier_2copy(a_ov), b_max)
    ax.fill_between(a_ov, 2.0 - a_ov, bf_ov, color="#d6c8f5", alpha=0.82, zorder=4)

    # Shade surviving 2-copy candidate wedge: a in [a_*(2), 2), b >= b_F(a)
    a_surv = np.linspace(a_star_2, 1.999, 300)
    bf_surv = b_fourier_2copy(a_surv)
    ax.fill_between(a_surv, bf_surv, b_max, color="#fff3cd", alpha=0.88, zorder=2)

    # Boundary curves
    ax.plot(a_1to2, 2.0 - a_1to2, color="#495057", lw=1.6, ls="-", zorder=6)
    ax.axvline(1.0, color="#495057", lw=1.5, ls="-", zorder=6)
    ax.axvline(2.0, color="#198754", lw=2.0, ls="-", zorder=6)
    ax.axvline(a_star_2, ymin=(2.0 - a_star_2) / b_max, ymax=1.0, color="#b02a37", lw=2.2, ls="--", zorder=7)
    ax.plot(a_f, bf, color="#0d6efd", lw=2.2, ls="-", zorder=7)

    # n=3 and n=4 Fourier curves inside surviving wedge
    a_w = np.linspace(a_star_2, 1.995, 180)
    bf3 = np.array([min(b_fourier_ncopy(float(x), 3), b_max) for x in a_w])
    bf4 = np.array([min(b_fourier_ncopy(float(x), 4), b_max) for x in a_w])
    ax.plot(a_w, bf3, color="#084298", lw=1.5, ls=":", zorder=7)
    ax.plot(a_w, bf4, color="#052c65", lw=1.5, ls="-.", zorder=7)

    # Clean benchmark points with white pill bboxes where needed
    pill = dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.82)
    pts = [
        (1.0, 1.0, r"Choi $\Phi[1,1,0]$", (1.06, 1.48), "#7a1c24"),
        (1.0, 6.0, r"$\Phi[1,6,0]$ (2-copy fails)", (1.06, 6.72), "#5a189a"),
        (1.5, 2.0798, r"$b_{\mathrm{F}}(\frac{3}{2})=2.080$", (1.17, 2.38), "#084298"),
        (1.75, 0.7839, r"$b_{\mathrm{F}}(\frac{7}{4})=0.784$", (1.76, 1.55), "#084298"),
    ]
    for px, py, lbl, (tx, ty), col in pts:
        ax.scatter([px], [py], s=40, color=col, edgecolor="white", linewidth=0.9, zorder=9)
        ax.annotate(lbl, xy=(px, py), xytext=(tx, ty), fontsize=8.3, color=col, bbox=pill,
                    arrowprops=dict(arrowstyle="->", color=col, lw=0.9, shrinkA=2, shrinkB=4),
                    zorder=10)

    # Clean region labels with zero overlap
    ax.text(0.875, 4.2, "Not 1-copy\npositive\n($a < 1$)", ha="center", va="center", fontsize=8.5, color="#495057")
    ax.text(1.51, 5.15, "DAG obstruction\n$a < a_*(2) \\approx 1.713$\n(fails $\\forall b > 0$)", ha="center", va="center",
            fontsize=8.6, fontweight="bold", color="#842029")
    ax.text(1.855, 5.9, "Unrefuted at $n=2$\n(all collapse\nat finite $n$)", ha="center", va="center",
            fontsize=8.3, color="#664d03")
    ax.text(2.08, 4.2, "CP\n($a \\geq 2$)", ha="center", va="center", fontsize=8.8, fontweight="bold", color="#146c43")

    # Place legend cleanly BELOW the x-axis so nothing inside the plot is obscured!
    handles = [
        Patch(facecolor="#d6c8f5", edgecolor="#6f42c1", label="Both DAG & Fourier ($n=2$ fail)"),
        Patch(facecolor="#f8d7da", edgecolor="#b02a37", label="DAG-only ($n=2$ fail, large $b$)"),
        Patch(facecolor="#cfe2ff", edgecolor="#0d6efd", label="Fourier-only ($n=2$ fail, $a \\geq a_*(2)$)"),
        Patch(facecolor="#fff3cd", edgecolor="#997404", label="Unrefuted at $n=2$ (dotted/dash-dot: $n=3,4$ Fourier)"),
    ]
    ax.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.5, -0.145),
              ncol=2, framealpha=0.96, edgecolor="#ced4da")

    ax.set_xlim(0.75, 2.16)
    ax.set_ylim(0.0, b_max)
    ax.set_xlabel(r"Diagonal parameter $a$")
    ax.set_ylabel(r"Cyclic-shift parameter $b$ (with $c = 0$)")
    ax.set_title(r"Exact 2-Copy Positivity Obstruction Diagram for Generalized Choi Maps $\Phi[a,b,0]$")
    ax.grid(True, linestyle=":", alpha=0.35)
    fig.tight_layout()
    fig.savefig(OUT / "fig1_choi_phase_diagram_2copy.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 3.95), gridspec_kw={"width_ratios": [1.05, 1.25]})

    # Panel (a): Directed Torus G_{3,2} and optimal 4-vertex DAG S_2
    S2 = {(0, 2): 0, (2, 0): 1, (0, 0): 2, (1, 1): 3}
    for i in range(3):
        for j in range(3):
            in_s2 = (i, j) in S2
            fc = "#d6336c" if in_s2 else "#f1f3f5"
            ec = "#86193f" if in_s2 else "#adb5bd"
            tc = "white" if in_s2 else "#495057"
            ax1.scatter([i], [j], s=520 if in_s2 else 340, facecolor=fc, edgecolor=ec, lw=1.6, zorder=5)
            lbl = f"({i},{j})\nr={S2[(i,j)]}" if in_s2 else f"({i},{j})"
            ax1.text(i, j, lbl, ha="center", va="center", fontsize=7.5 if in_s2 else 7.8,
                     fontweight="bold" if in_s2 else "normal", color=tc, zorder=6)

    edges = [
        ((0, 2), (0, 0), -0.38),
        ((2, 0), (0, 0), 0.38),
        ((0, 0), (1, 1), 0.0),
    ]
    for (x1, y1), (x2, y2), rad in edges:
        arr = FancyArrowPatch((x1, y1), (x2, y2),
                              connectionstyle=f"arc3,rad={rad}",
                              arrowstyle="-|>", mutation_scale=13,
                              lw=2.0, color="#a61e4d", shrinkA=16, shrinkB=16, zorder=4)
        ax1.add_patch(arr)

    ax1.text(1.0, -0.56, r"Optimal DAG $S_2$ (63 of size 4; 0 of size $\geq 5$)",
             ha="center", va="center", fontsize=7.8, color="#343a40")
    ax1.set_xlim(-0.55, 2.55)
    ax1.set_ylim(-0.78, 2.52)
    ax1.set_xticks([0, 1, 2])
    ax1.set_yticks([0, 1, 2])
    ax1.set_xlabel(r"Coordinate $u_1 \in \mathbb{Z}_3$")
    ax1.set_ylabel(r"Coordinate $u_2 \in \mathbb{Z}_3$")
    ax1.set_title(r"(a) Optimal Acyclic Support $S_2$ on $\vec{G}_{3,2}$")
    ax1.grid(True, linestyle=":", alpha=0.35)

    # Panel (b): Rapid convergence of DAG obstruction threshold a_*(S_n) -> 2
    ns = np.array([1, 2, 3, 4])
    a_dag = np.array([1.0, 1.71298487, 1.95007925, 1.99706136])
    gaps = 2.0 - a_dag

    ax2.plot(ns, gaps, marker="o", ms=7, lw=2.2, color="#b02a37", label=r"Explicit DAG gap $2 - a_*(S_n)$", zorder=5)
    ax2.axhline(1.0, color="#6c757d", ls="--", lw=1.4, label=r"Boolean subcube $Q_n$ gap ($2 - 1 = 1$)", zorder=3)

    pill = dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.86)
    annots = [
        (1, 1.0, (0.95, 0.36), "left", "$a_*(1) = 1.0000$\n(gap $1.0000$)"),
        (2, gaps[1], (2.18, 0.48), "left", "$a_*(2) \\approx 1.7130$\n(gap $0.2870$)"),
        (3, gaps[2], (3.12, 0.115), "left", "$a_*(3) > 1.950079$\n(gap $< 0.0500$)"),
        (4, gaps[3], (3.62, 0.014), "right", "$a_*(4) > 1.997061$\n(gap $< 0.0030$)"),
    ]
    for x, y, (tx, ty), ha, text in annots:
        ax2.annotate(text, xy=(x, y), xytext=(tx, ty), ha=ha, va="center",
                     fontsize=7.8, color="#842029", bbox=pill,
                     arrowprops=dict(arrowstyle="->", color="#842029", lw=0.85, shrinkA=2, shrinkB=5),
                     zorder=8)

    ax2.set_yscale("log")
    ax2.set_xlim(0.75, 4.38)
    ax2.set_ylim(1.2e-3, 2.6)
    ax2.set_xticks([1, 2, 3, 4])
    ax2.set_xticklabels(["$n=1$\n($|S|=2$)", "$n=2$\n($|S|=4$)", "$n=3$\n($|S|=8$)", "$n=4$\n($|S|=16$)"])
    ax2.set_ylabel(r"Distance to CP boundary $2 - a_*(n)$ (log scale)")
    ax2.set_title(r"(b) $b\to\infty$ DAG Obstruction Approach to $a=2$")
    ax2.legend(loc="lower left", framealpha=0.95)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35)

    fig.tight_layout()
    fig.savefig(OUT / "fig2_dag_torus_and_threshold_staircase.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 3.95))

    # Panel (a): Exact minimal copy number n_F(a, b) vs b
    b_vals = np.linspace(0.5, 25.0, 250)
    curves = [
        (1.25, r"$a = 5/4$", "#0d6efd", "-"),
        (1.50, r"$a = 3/2$", "#6f42c1", "--"),
        (1.75, r"$a = 7/4$", "#d6336c", "-."),
        (1.90, r"$a = 19/10$", "#dc3545", ":"),
    ]
    for a_val, lbl, col, ls in curves:
        n_vals = []
        valid_b = []
        for b in b_vals:
            if a_val + b < 2.0:
                continue
            valid_b.append(b)
            num = b * b + (2.0 - a_val) * b + (2.0 - a_val) ** 2
            den = (a_val + b - 2.0) ** 2
            if den <= 0:
                n_vals.append(2)
            else:
                ratio = num / den
                n_req = max(2, math.floor(2.0 * math.log(a_val) / math.log(ratio)) + 2)
                n_vals.append(n_req)
        ax1.plot(valid_b, n_vals, color=col, lw=2.0, ls=ls, label=lbl)

    ax1.set_xlim(0.0, 25.0)
    ax1.set_ylim(1.5, 115.0)
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Shift parameter $b$ ($c = 0$)")
    ax1.set_ylabel(r"Exact Fourier collapse copy $n_{\mathrm{F}}(a, b)$")
    ax1.set_title(r"(a) Exact $n$-Copy Fourier Collapse Thresholds")
    ax1.legend(loc="upper left", framealpha=0.95)
    ax1.grid(True, which="both", linestyle=":", alpha=0.35)

    # Panel (b): Interior c > 0 2-copy failure slice at a = 1
    b_grid = np.linspace(0.4, 3.5, 400)
    c_grid = np.linspace(0.0, 0.32, 320)
    B, C = np.meshgrid(b_grid, c_grid)
    a0 = 1.0
    pos_mask = (a0 + B + C >= 2.0)
    indec_mask = pos_mask & (4.0 * B * C < 1.0)
    lhs = (a0 * (a0 + B + C - 2.0) + np.sqrt(np.maximum(B * C, 0.0)) * (a0 + B + C + 1.0)) ** 2
    u = a0 - 2.0
    rhs = u * u + B * B + C * C - u * B - u * C - B * C
    fail2_mask = indec_mask & (lhs < rhs)

    Z = np.zeros_like(B)
    Z[pos_mask & (~indec_mask)] = 1.0
    Z[indec_mask & (~fail2_mask)] = 2.0
    Z[fail2_mask] = 3.0

    cmap = ListedColormap(["#e9ecef", "#d4edda", "#fff3cd", "#f8d7da"])
    ax2.pcolormesh(B, C, Z, cmap=cmap, shading="auto", vmin=0, vmax=3, zorder=1)
    ax2.plot(b_grid, np.maximum(0.0, 1.0 - b_grid), color="#495057", lw=1.4, zorder=4)
    ax2.plot(b_grid, 0.25 / b_grid, color="#198754", lw=1.8, ls="--", zorder=5, label=r"Decomposable boundary $4bc=1$")
    ax2.contour(B, C, rhs - lhs, levels=[0.0], colors=["#b02a37"], linewidths=2.0, zorder=6)

    pill = dict(boxstyle="round,pad=0.15", facecolor="white", edgecolor="none", alpha=0.85)
    cert_pts = [
        (1.0, 0.10, (1.42, 0.185), "(1, 1, 1/10)"),
        (2.0, 0.05, (2.15, 0.125), "(1, 2, 1/20)"),
        (3.0, 0.01, (2.62, 0.068), "(1, 3, 1/100)"),
    ]
    for px, py, (tx, ty), lbl in cert_pts:
        ax2.scatter([px], [py], s=42, color="#842029", edgecolor="white", lw=0.8, zorder=8)
        ax2.annotate(lbl, xy=(px, py), xytext=(tx, ty), fontsize=7.6, color="#842029", bbox=pill,
                     arrowprops=dict(arrowstyle="->", color="#842029", lw=0.85, shrinkA=2, shrinkB=4), zorder=9)

    ax2.text(2.50, 0.225, "Decomposable\n($4bc \\geq 1$)", ha="center", va="center",
             fontsize=8.3, color="#146c43", fontweight="bold")
    ax2.text(1.78, 0.014, "2-copy fails ($c>0$)", ha="center", va="bottom",
             fontsize=8.0, color="#842029", fontweight="bold")

    ax2.set_xlim(0.6, 3.5)
    ax2.set_ylim(0.0, 0.30)
    ax2.set_xlabel(r"Shift parameter $b$ (slice $a = 1$)")
    ax2.set_ylabel(r"Reverse-shift parameter $c$")
    ax2.set_title(r"(b) Interior ($c > 0$) 2-Copy Failure ($a = 1$)")
    ax2.legend(loc="upper right", framealpha=0.95)
    ax2.grid(True, linestyle=":", alpha=0.3)

    fig.tight_layout()
    fig.savefig(OUT / "fig3_fourier_ncopy_collapse_and_interior.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED 3 POLISHED PUBLICATION FIGURES AT 300 DPI IN", OUT)
