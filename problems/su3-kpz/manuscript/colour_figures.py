"""Figures for the simulations of the classical colour circuit.

Usage: python3 colour_figures.py curves.csv colour_circuit.csv [output directory]

curves.csv is written by `stationary_kpz --table curves.csv`, and
colour_circuit.csv by `colour_circuit.py ... --csv colour_circuit.csv`. The
script draws three figures from these two files, the same numbers as in the
tables of the manuscript:

    colour_time.pdf     both statistics against the number of periods,
    colour_pairs.pdf    their differences between neighbouring colour numbers,
    colour_number.pdf   the first statistic against the colour number, and
                        its analogue along the curve at 16,384 periods.

Error bars are one standard error of sampling. Like the errors in the tables,
they say nothing about the distance between a finite number of periods and
the limit. Requires NumPy and Matplotlib.
"""
import csv
import sys
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

COLOURS = (2, 3, 4, 5, 6, 8, 12, 16)
# Two, three and four colours, the subject of the conjecture, are drawn in three
# distinct hues and labelled on the plot. The larger colour numbers, which test
# the approach to the proved limit, are drawn in a grey ramp, darker for larger d.
STYLE = {
    2: ("#257de0", "o"), 3: ("#f47230", "s"), 4: ("#00b894", "D"),
    5: ("#adadad", "v"), 6: ("#8a8a8a", "^"), 8: ("#666666", "<"),
    12: ("#424242", ">"), 16: ("#191919", "p"),
}
PAIRS = ((2, 3), (3, 4), (4, 5), (5, 6), (6, 8), (8, 12), (12, 16))
PAIR_STYLE = dict(zip(PAIRS, (("#257de0", "o"), ("#f47230", "s"), ("#00b894", "D"),
                              ("#adadad", "v"), ("#8a8a8a", "^"), ("#666666", "<"),
                              ("#191919", "p"))))
# Three times in the figure against the colour number. The points keep the
# colours of their colour numbers; grey lines, darker for later times, join the
# points of one time.
TIMES = (1024, 8192, 65536)
TIME_LINES = ("#adadad", "#666666", "#191919")
CURVE_PERIODS = 16384
POINTS = ("0.5", "1.0", "1.4", "2.0", "2.5", "3.0")
INK, GRID = "#191919", "#e7e7e7"

plt.rcParams.update({
    "font.family": "serif", "font.serif": ["cmr10"], "mathtext.fontset": "cm",
    "axes.formatter.use_mathtext": True, "axes.unicode_minus": False,
    "font.size": 8.5, "axes.labelsize": 8.5, "legend.fontsize": 8,
    "xtick.labelsize": 8, "ytick.labelsize": 8,
    "axes.edgecolor": "#474747", "axes.linewidth": 0.6, "axes.labelcolor": INK,
    "xtick.color": "#474747", "ytick.color": "#474747",
    "xtick.major.width": 0.6, "ytick.major.width": 0.6,
    "lines.linewidth": 1.0, "lines.markersize": 3.2,
    "errorbar.capsize": 1.5, "pdf.fonttype": 42,
})


def read_summary(path):
    rows = list(csv.DictReader(open(path)))
    table = {(int(r["d"]), int(r["periods"])): r for r in rows}
    times = sorted({int(r["periods"]) for r in rows})
    return table, times


def read_curves(path):
    rows = np.loadtxt(path, delimiter=",", skiprows=1)
    u = rows[:, 0] / 20
    kpz = (rows[:, 1] + rows[:, 2]) / 2e10
    large = (rows[:, 3] + rows[:, 4]) / 2e10
    return u, kpz, large


def series(table, times, d, value):
    """Values and errors in thousandths at the recorded times."""
    keep = [t for t in times if (d, t) in table]
    v = np.array([value(table[d, t])[0] for t in keep]) * 1e3
    e = np.array([value(table[d, t])[1] for t in keep]) * 1e3
    return np.array(keep, dtype=float), v, e


def delta(row):
    return float(row["difference_1.4"]), float(row["difference_1.4_se"])


def moment(row):
    return (float(row["moment_ratio"]) - float(row["moment_ratio_kpz"]),
            float(row["moment_ratio_se"]))


def axes_style(ax):
    ax.grid(True, color=GRID, linewidth=0.5)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)


def time_axis(ax, times):
    ax.set_xscale("log", base=2)
    ticks = [t for t in times if np.log2(t) % 2 == 0]
    ax.set_xticks(ticks)
    ax.set_xticklabels([f"$2^{{{int(np.log2(t))}}}$" for t in ticks])
    ax.set_xticks([], minor=True)
    ax.set_xlim(times[0] / 1.4, times[-1] * 3.2)
    ax.set_xlabel("periods $n$")


KPZ_LINE = dict(color=INK, linewidth=0.8, linestyle="--")
LIMIT_LINE = dict(color=INK, linewidth=1.0, linestyle=":")


def reference(ax, y, style):
    ax.axhline(y, zorder=1, **style)


def end_labels(ax, ends, x):
    """Names of the highlighted lines at their right ends, spread apart."""
    ends = sorted(ends, key=lambda e: e[1])
    lo, hi = ax.get_ylim()
    gap = 0.055 * (hi - lo)
    placed = []
    for text, y in ends:
        if placed and y - placed[-1] < gap:
            y = placed[-1] + gap
        placed.append(y)
        ax.annotate(text, (x, y), xytext=(3, 0), textcoords="offset points",
                    ha="left", va="center", fontsize=7.5, color=INK)


def draw_time_panel(ax, table, times, value, limit, ylabel):
    n = len(COLOURS)
    ends = []
    for i, d in enumerate(COLOURS):
        colour, marker = STYLE[d]
        t, v, e = series(table, times, d, value)
        t = t * 2 ** (0.035 * (i - (n - 1) / 2))
        ax.errorbar(t, v, yerr=e, color=colour, marker=marker, markeredgewidth=0,
                    elinewidth=0.7, zorder=3 if d <= 4 else 2)
        if d <= 4:
            ends.append((f"$d={d}$", v[-1]))
    time_axis(ax, times)
    axes_style(ax)
    ax.set_ylabel(ylabel)
    reference(ax, 0.0, KPZ_LINE)
    reference(ax, limit, LIMIT_LINE)
    end_labels(ax, ends, times[-1] * 1.12)


def colour_legend(fig):
    handles = [Line2D([], [], color=STYLE[d][0], marker=STYLE[d][1], markeredgewidth=0,
                      label=f"$d={d}$") for d in COLOURS]
    handles += [Line2D([], [], label="stationary KPZ", **KPZ_LINE),
                Line2D([], [], label=r"$d=\infty$, proved limit", **LIMIT_LINE)]
    fig.legend(handles=handles, loc="lower center", ncol=5, frameon=False,
               handlelength=2.2, columnspacing=1.6, bbox_to_anchor=(0.5, 0.0))


def figure_time(table, times, out):
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 3.0))
    row = table[COLOURS[0], times[0]]
    large_delta = float(row["large_d_1.4"]) * 1e3
    large_moment = (float(row["moment_ratio_large_d"]) - float(row["moment_ratio_kpz"])) * 1e3
    draw_time_panel(axes[0], table, times, delta, large_delta,
                    r"$10^3\,\Delta_n$")
    draw_time_panel(axes[1], table, times, moment, large_moment,
                    r"$10^3\,(Q_n-Q_{\rm K})$")
    for ax, tag in zip(axes, "ab"):
        ax.set_title(f"({tag})", loc="left", fontsize=8.5)
    colour_legend(fig)
    fig.tight_layout(rect=(0, 0.13, 1, 1), w_pad=2.0)
    fig.savefig(out)
    plt.close(fig)


def figure_pairs(table, times, out):
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 3.0))
    for ax, value, ylabel in ((axes[0], delta, r"$10^3\,(\Delta_n(d)-\Delta_n(d'))$"),
                              (axes[1], moment, r"$10^3\,(Q_n(d)-Q_n(d'))$")):
        ends = []
        for i, pair in enumerate(PAIRS):
            colour, marker = PAIR_STYLE[pair]
            t, a, ea = series(table, times, pair[0], value)
            _, b, eb = series(table, times, pair[1], value)
            t = t * 2 ** (0.035 * (i - (len(PAIRS) - 1) / 2))
            ax.errorbar(t, a - b, yerr=np.hypot(ea, eb), color=colour, marker=marker,
                        markeredgewidth=0, elinewidth=0.7, zorder=3 if pair[1] <= 5 else 2)
            if pair[1] <= 5:
                ends.append((f"${pair[0]},{pair[1]}$", (a - b)[-1]))
        time_axis(ax, times)
        axes_style(ax)
        ax.axhline(0.0, color=INK, linewidth=0.8, zorder=1)
        ax.set_ylabel(ylabel)
        end_labels(ax, ends, times[-1] * 1.12)
    for ax, tag in zip(axes, "ab"):
        ax.set_title(f"({tag})", loc="left", fontsize=8.5)
    handles = [Line2D([], [], color=PAIR_STYLE[p][0], marker=PAIR_STYLE[p][1],
                      markeredgewidth=0, label=f"$d,d'={p[0]},{p[1]}$") for p in PAIRS]
    fig.legend(handles=handles, loc="lower center", ncol=len(PAIRS), frameon=False,
               handlelength=1.6, columnspacing=0.9, bbox_to_anchor=(0.5, 0.0))
    fig.tight_layout(rect=(0, 0.08, 1, 1), w_pad=2.0)
    fig.savefig(out)
    plt.close(fig)


def figure_number(table, times, curves, out):
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 3.0))
    ax = axes[0]
    limit = float(table[COLOURS[0], times[0]]["large_d_1.4"]) * 1e3
    shown = [t for t in TIMES if t in times]
    for j, (t, line) in enumerate(zip(shown, TIME_LINES)):
        x = np.array([1 / d for d in COLOURS]) + 0.004 * (j - (len(shown) - 1) / 2)
        v = np.array([delta(table[d, t])[0] for d in COLOURS]) * 1e3
        e = np.array([delta(table[d, t])[1] for d in COLOURS]) * 1e3
        ax.plot(x, v, color=line, linewidth=0.9, zorder=2,
                label=f"$n=2^{{{int(np.log2(t))}}}$")
        for k, d in enumerate(COLOURS):
            colour, marker = STYLE[d]
            ax.errorbar(x[k], v[k], yerr=e[k], color=colour, marker=marker,
                        markeredgewidth=0, elinewidth=0.7, zorder=3)
    ax.plot([0], [limit], marker="*", markersize=7, color=INK, linestyle="none",
            label=r"$d=\infty$, proved", zorder=4)
    reference(ax, 0.0, KPZ_LINE)
    ticks = (2, 3, 4, 6, 8, 16)
    ax.set_xticks([0] + [1 / d for d in ticks])
    ax.set_xticklabels([r"$\infty$"] + [f"${d}$" for d in ticks])
    ax.set_xlim(-0.025, 0.53)
    ax.set_xlabel(r"colour number $d$ (scale linear in $1/d$)")
    ax.set_ylabel(r"$10^3\,\Delta_n$")
    axes_style(ax)
    ax.legend(loc="upper left", frameon=False, handlelength=1.6, ncol=2,
              columnspacing=1.0)

    ax = axes[1]
    u, kpz, large = curves
    keep = u <= 3.6
    ax.plot(u[keep], 1e3 * (large[keep] - kpz[keep]), zorder=1, **LIMIT_LINE)
    reference(ax, 0.0, KPZ_LINE)
    x = np.array([float(p) for p in POINTS])
    for i, d in enumerate(COLOURS):
        colour, marker = STYLE[d]
        row = table[d, CURVE_PERIODS]
        v = np.array([float(row["difference_" + p]) for p in POINTS]) * 1e3
        e = np.array([float(row["difference_" + p + "_se"]) for p in POINTS]) * 1e3
        ax.errorbar(x + 0.035 * (i - (len(COLOURS) - 1) / 2), v, yerr=e, color=colour,
                    marker=marker, markeredgewidth=0, linestyle="none", elinewidth=0.7,
                    zorder=3 if d <= 4 else 2)
    ax.set_xlim(0, 3.6)
    ax.set_xlabel(r"position $u$ in units of the width")
    ax.set_ylabel(r"$10^3\,(\Gamma_n(A_nu)/A_n-\Gamma_{\rm K}(a_*u)/a_*)$")
    axes_style(ax)
    for ax, tag in zip(axes, "ab"):
        ax.set_title(f"({tag})", loc="left", fontsize=8.5)
    colour_legend(fig)
    fig.tight_layout(rect=(0, 0.13, 1, 1), w_pad=2.0)
    fig.savefig(out)
    plt.close(fig)


def main():
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__.split("\n\n")[1])
    curves = read_curves(Path(sys.argv[1]))
    table, times = read_summary(Path(sys.argv[2]))
    # Draw only the colour numbers that are in the summary.
    global COLOURS, PAIRS
    COLOURS = tuple(d for d in COLOURS if all((d, n) in table for n in times))
    PAIRS = tuple(p for p in PAIRS if p[0] in COLOURS and p[1] in COLOURS)
    out = Path(sys.argv[3]) if len(sys.argv) == 4 else Path(".")
    figure_time(table, times, out / "colour_time.pdf")
    figure_pairs(table, times, out / "colour_pairs.pdf")
    figure_number(table, times, curves, out / "colour_number.pdf")


if __name__ == "__main__":
    main()
