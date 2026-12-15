"""Width-matched comparison of the classical colour circuit with stationary KPZ.

Usage: python3 colour_circuit.py curves.csv run.tsv [run.tsv ...] [--csv out.csv]
                                  [--kurtosis-csv out.csv]

curves.csv is written by `stationary_kpz --table curves.csv` and contains
enclosures of the normalized covariance Gamma(A u)/A at u = k/20, for the
stationary KPZ function and for the limit of many colours. Each run.tsv is
an output file of colour_circuit.cpp. Files with the same number of colours
and the same step are pooled, also when they differ in length or ring size,
and a file from a run that is still in progress contributes its complete
samples.

For every colour number and every recorded number of periods n the script
prints the width A_n = Gamma_n(0) and the differences

    Gamma_n(A_n u)/A_n - Gamma_KPZ(A u)/A        (u = 1.4 and a few others).

It also prints the ratio of the second spatial moment to the square of the
first absolute moment of the profile, which is the integral of Gamma_n over
the line divided by A_n^2. The integral is cut off at 4.5 widths, where the
reference curves end, and the same cut is applied to them.

The samples are split into disjoint groups. A standard error is the standard
deviation of the statistic over the group means divided by the square root of
the number of groups, so it accounts for the division by the fitted width.
These errors are for sampling only. They say nothing about the difference
between a finite number of periods and the limit.

For each step and pair of successive colour numbers in the input, the
script also reports the difference at u = 1.4. Seeds shared between
two runs must stay in the same group when estimating its error.

The last block fits `limit + c n^(-p)` to the differences at u = 1.4 for
several assumed powers p. Nothing fixes the power, and the fitted limits
change with it, so they are an illustration and not an estimate.

Output files of colour_circuit.cpp compiled with -DMOMENTS are recognized by
their column line. For them the script prints instead the excess kurtosis
m4/m2^2 - 3 of the transfer through one cut, with errors from the same kind of
groups, and the width (d^2-1) m2 / (2 (1-1/d) W), which should agree with the
width A_n of the covariance runs.

Requires NumPy and SciPy.
"""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline

TEST = 1.4
POINTS = (0.5, 1.0, 1.4, 2.0, 2.5, 3.0)
CUT = 4.5
GROUPS = 32


def reference(path):
    rows = np.loadtxt(path, delimiter=",", skiprows=1)
    u = rows[:, 0] / 20
    kpz = (rows[:, 1] + rows[:, 2]) / 2e10
    large = (rows[:, 3] + rows[:, 4]) / 2e10
    return {round(a, 2): (b, c) for a, b, c in zip(u, kpz, large)}


def reference_moments(path):
    """Twice the integral of Gamma(A u)/A over 0 <= u <= CUT for both curves."""
    rows = np.loadtxt(path, delimiter=",", skiprows=1)
    u = rows[:, 0] / 20
    assert u[-1] >= CUT
    curves = ((rows[:, 1] + rows[:, 2]) / 2e10, (rows[:, 3] + rows[:, 4]) / 2e10)
    return tuple(2 * float(CubicSpline(u, c).integrate(0, CUT)) for c in curves)


def load(path):
    """Complete samples of one output file, sorted by seed."""
    with path.open() as fp:
        header = dict(tok.split("=") for tok in fp.readline().split()[1:])
    t0, t1, cells = (int(header[k]) for k in ("min", "max", "cells"))
    lam, d = float(header["lambda"]), int(header["d"])
    ts = t0 * 2 ** np.arange((t1 // t0).bit_length())
    widths = 0.5 * np.cbrt((d + 1) * lam ** 2 * ts ** 2)
    lags = np.floor(0.5 + np.outer(widths, np.arange(97) / 12))
    if cells <= 2 * t1 + lags.max():
        raise ValueError("periodic causal cones may meet")
    data = np.loadtxt(path, ndmin=2)
    if data.size == 0:
        return (d, lam), ts, cells, np.empty((0, len(ts), 97)), np.empty(0, dtype=np.int64)
    data = data[np.lexsort((data[:, 1], data[:, 0]))]
    seeds, counts = np.unique(data[:, 0], return_counts=True)
    data = data[np.isin(data[:, 0], seeds[counts == len(ts)])]
    data = data.reshape(-1, len(ts), 100)
    assert np.all(data[:, :, 1] == ts) and np.all(np.isfinite(data))
    return (d, lam), ts, cells, data[:, :, 3:], data[:, 0, 0].astype(np.int64)


MOMENT_COLUMNS = "# seed t width m2 m4"


def is_moments(path):
    with path.open() as fp:
        fp.readline()
        return fp.readline().strip() == MOMENT_COLUMNS


def load_moments(path):
    """Complete samples of one file of single-cut moments."""
    with path.open() as fp:
        header = dict(tok.split("=") for tok in fp.readline().split()[1:])
    t0, t1, cells = (int(header[k]) for k in ("min", "max", "cells"))
    lam, d = float(header["lambda"]), int(header["d"])
    ts = t0 * 2 ** np.arange((t1 // t0).bit_length())
    data = np.loadtxt(path, ndmin=2)
    if data.size == 0:
        return (d, lam), ts, t1, cells, np.empty((0, len(ts), 5))
    data = data[np.lexsort((data[:, 1], data[:, 0]))]
    seeds, counts = np.unique(data[:, 0], return_counts=True)
    data = data[np.isin(data[:, 0], seeds[counts == len(ts)])].reshape(-1, len(ts), 5)
    assert np.all(data[:, :, 1] == ts) and np.all(np.isfinite(data))
    return (d, lam), ts, t1, cells, data


def kurtosis(paths, max_groups, csv_path=None):
    """Excess kurtosis of the transfer through one cut, pooled over files.

    At n periods a sample from a run of N periods on a ring of c cells averages
    over c N/n pairs of a cut and a block, and it is weighted by that number.
    """
    runs = {}
    for path in paths:
        key, ts, t1, cells, data = load_moments(path)
        for i, t in enumerate(ts):
            entry = runs.setdefault(key, {}).setdefault(int(t), [])
            entry.append((data[:, i, 3], data[:, i, 4], np.full(len(data), cells * (t1 / t)),
                          data[:, i, 0].astype(np.int64), data[:, i, 2]))
    rows = []
    for (d, lam), times in sorted(runs.items()):
        print(f"\nd = {d}, step {lam}: transfer through one cut")
        print("periods   samples   width A_n              excess kurtosis")
        for t in sorted(times):
            m2, m4, w, seeds, width = (np.concatenate(c) for c in zip(*times[t]))
            if len(seeds) == 0:
                continue
            groups = next((m for m in range(max_groups, 1, -1)
                           if np.unique(seeds % m).size == m), None)
            if groups is None:
                continue

            def stats(k):
                a2 = (w[k] * m2[k]).sum() / w[k].sum()
                a4 = (w[k] * m4[k]).sum() / w[k].sum()
                return np.array([(d * d - 1) * a2 / (2 * (1 - 1 / d) * width[0]),
                                 a4 / a2 ** 2 - 3])
            full = stats(slice(None))
            part = np.array([stats(seeds % groups == g) for g in range(groups)])
            se = part.std(axis=0, ddof=1) / np.sqrt(groups)
            print(f"{t:7d}   {len(seeds):7d}   {full[0]:.6f} +- {se[0]:.6f}   "
                  f"{full[1]:+.6f} +- {se[1]:.6f}   ({groups} groups)")
            rows.append(dict(d=d, step=lam, periods=t, samples=len(seeds), groups=groups,
                             width=full[0], width_se=se[0],
                             excess_kurtosis=full[1], excess_kurtosis_se=se[1]))
    if csv_path and rows:
        with csv_path.open("w", newline="") as fp:
            writer = csv.DictWriter(fp, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)


def pool(paths):
    """Group the files by colour number and step, and by number of periods.

    Runs of different lengths can be mixed. At n periods a sample from a run
    of N periods on a ring of c cells is an average over c N/n pairs of a cut
    and a block, and it is weighted by that number.
    """
    runs = {}
    for path in paths:
        key, ts, cells, y, seeds = load(path)
        if not len(y):
            continue
        for i, t in enumerate(ts):
            entry = runs.setdefault(key, {}).setdefault(int(t), ([], [], []))
            entry[0].append(y[:, i])
            entry[1].append(np.full(len(y), cells * (ts[-1] / t)))
            entry[2].append(seeds)
    return runs


def statistics(x, gamma, ref):
    """Width, normalized covariances minus stationary KPZ, and moment ratio.

    The even function V(x) = x + Gamma(x) is interpolated by a cubic spline
    with slope zero at the origin and slope one at the last lag. The last
    entry is twice the integral of Gamma over 0 <= x <= CUT A, divided by A^2.
    """
    x, keep = np.unique(x, return_index=True)
    v = CubicSpline(x, x + gamma[keep], bc_type=((1, 0.0), (1, 1.0)))
    a = gamma[0]
    assert x[-1] >= CUT * a
    moment = 2 * (float(v.integrate(0, CUT * a)) / a ** 2 - CUT ** 2 / 2)
    return np.array([a] + [v(a * u) / a - u - ref[u][0] for u in POINTS] + [moment])


def analyse(key, times, ref, groups=GROUPS):
    d, lam = key
    ts = np.array(sorted(times))
    full, se, parts, counts = [], [], [], []
    for t in ts:
        y = np.concatenate(times[t][0])
        w = np.concatenate(times[t][1])
        group = np.concatenate(times[t][2]) % groups
        width = 0.5 * np.cbrt((d + 1) * lam ** 2 * float(t) ** 2)
        x = np.floor(0.5 + width * np.arange(97) / 12) / width
        mean = lambda k: (w[k, None] * y[k]).sum(axis=0) / w[k].sum()
        full.append(statistics(x, mean(slice(None)), ref))
        part = np.array([statistics(x, mean(group == g), ref) for g in range(groups)])
        parts.append(part)
        se.append(part.std(axis=0, ddof=1) / np.sqrt(groups))
        counts.append(len(y))
    return ts, np.array(full), np.array(se), np.array(parts).transpose(1, 0, 2), counts


def pair_errors(first, second):
    """Use paired groups if the seed sets overlap, independent errors otherwise."""
    mean_a, se_a, parts_a, seeds_a = first
    mean_b, se_b, parts_b, seeds_b = second
    common = np.intersect1d(seeds_a, seeds_b).size
    if common:
        se = (parts_a - parts_b).std(ddof=1) / np.sqrt(len(parts_a))
    else:
        se = np.hypot(se_a, se_b)
    return mean_a - mean_b, se, common


def fit(ts, values, weights, powers, first):
    k = ts >= first
    design = np.column_stack([np.ones(k.sum())] + [ts[k] ** (-p) for p in powers])
    root = np.sqrt(weights[k])
    coeff, *_ = np.linalg.lstsq(design * root[:, None], values[k] * root, rcond=None)
    misfit = float((((design @ coeff - values[k]) ** 2) * weights[k]).sum())
    return coeff, misfit, int(k.sum()) - len(powers) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("curves", type=Path)
    parser.add_argument("runs", type=Path, nargs="+")
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--kurtosis-csv", type=Path,
                        help="summary of the single-cut moment files")
    parser.add_argument("--groups", type=int, default=GROUPS,
                        help="largest number of groups of samples used for the errors")
    args = parser.parse_args()
    moment_files = [p for p in args.runs if is_moments(p)]
    if moment_files:
        kurtosis(moment_files, args.groups, args.kurtosis_csv)
    args.runs = [p for p in args.runs if p not in moment_files]
    if not args.runs:
        return
    ref = reference(args.curves)
    moment_kpz, moment_large = reference_moments(args.curves)
    print(f"moment ratio cut at {CUT} widths: stationary KPZ {moment_kpz:.8f}, "
          f"large-d limit {moment_large:.8f}")
    column = 1 + POINTS.index(TEST)
    rows = []
    print(f"reference at u = {TEST}: large-d limit minus stationary KPZ = "
          f"{ref[TEST][1] - ref[TEST][0]:+.8f}")
    runs = pool(args.runs)
    seeds = {(key, t): np.concatenate(entry[2])
             for key, times in runs.items() for t, entry in times.items()}
    # A run in progress may still have empty groups.
    groups = next((m for m in range(args.groups, 1, -1)
                   if all(np.unique(s % m).size == m for s in seeds.values())), None)
    if not seeds or groups is None:
        parser.error("more complete samples are needed to estimate sampling errors")
    pairs = {}
    for key, times in sorted(runs.items()):
        ts, full, se, parts, counts = analyse(key, times, ref, groups)
        by_time = pairs.setdefault(key[1], {}).setdefault(key[0], {})
        for i, t in enumerate(ts):
            by_time[t] = full[i, column], se[i, column], parts[:, i, column], seeds[key, t]
        print(f"\nd = {key[0]}, step {key[1]}")
        print("periods   samples   width A_n              difference at u = 1.4"
              "     moment ratio")
        for t, f, s, c in zip(ts, full, se, counts):
            print(f"{t:7d}   {c:7d}   {f[0]:.6f} +- {s[0]:.6f}   {f[column]:+.6f} +- {s[column]:.6f}"
                  f"   {f[-1]:.6f} +- {s[-1]:.6f}")
            row = dict(d=key[0], step=key[1], periods=int(t), samples=c, width=f[0], width_se=s[0])
            for j, u in enumerate(POINTS):
                row[f"difference_{u}"] = f[1 + j]
                row[f"difference_{u}_se"] = s[1 + j]
                row[f"large_d_{u}"] = ref[u][1] - ref[u][0]
            row.update(moment_ratio=f[-1], moment_ratio_se=s[-1],
                       moment_ratio_kpz=moment_kpz, moment_ratio_large_d=moment_large)
            rows.append(row)
        print(f"differences at {ts[-1]} periods along the curve (large-d limit in brackets):")
        for j, u in enumerate(POINTS):
            print(f"   u = {u:3.1f}   {full[-1, 1 + j]:+.6f} +- {se[-1, 1 + j]:.6f}"
                  f"   [{ref[u][1] - ref[u][0]:+.6f}]")
        print("least-squares fits of the difference at u = 1.4 to limit + sum of c_p n^(-p).")
        print("The power is an assumption; compare the limits obtained from different powers.")
        weights = 1 / se[:, column] ** 2
        for powers in ((2 / 3,), (1 / 3,), (1 / 3, 2 / 3), (2 / 3, 4 / 3)):
            for first in (128, 256):
                coeff, misfit, dof = fit(ts, full[:, column], weights, powers, first)
                if dof < 1:
                    continue
                spread = np.array([fit(ts, p[:, column], weights, powers, first)[0][0] for p in parts])
                label = ", ".join(f"{p:.3f}" for p in powers)
                print(f"   powers {label:12s} from {first:4d} periods: limit {coeff[0]:+.6f} +- "
                      f"{spread.std(ddof=1) / np.sqrt(groups):.6f}, misfit {misfit:.1f} on {dof}")
    for step, by_d in sorted(pairs.items()):
        colours = sorted(by_d)
        for d, e in zip(colours, colours[1:]):
            print(f"\nd = {d} minus d = {e}, step {step}, u = {TEST}, {groups} groups")
            print("periods   difference and sampling error   shared seeds")
            for t in sorted(by_d[d].keys() & by_d[e].keys()):
                gap, err, shared = pair_errors(by_d[d][t], by_d[e][t])
                print(f"{t:7d}   {gap:+.8f} +- {err:.8f}   {shared:12d}")
    if args.csv:
        with args.csv.open("w", newline="") as fp:
            writer = csv.DictWriter(fp, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
