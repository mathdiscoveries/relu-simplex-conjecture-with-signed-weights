"""Draw a measure of equality and the simplex energies."""
from math import acos, cos, pi, sin, sqrt
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

NAVY, TEAL, RUST, GREY = '#1f3a5f', '#1b7f79', '#b5532a', '#8a94a3'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10.5,
                     'mathtext.fontset': 'dejavusans'})


def kernel(s):
    return (sqrt(max(0, 1 - s * s)) + s * (pi - acos(s))) / (2 * pi)


def energy(p):
    if p == 1:
        return 0.5
    return (kernel(1) + (p - 1) * kernel(-1 / (p - 1))) / p


fig, (left, right) = plt.subplots(
    1, 2, figsize=(9.4, 2.6), gridspec_kw={'width_ratios': [1, 1.25]})

ring = [2 * pi * k / 200 for k in range(201)]
left.plot([cos(t) for t in ring], [sin(t) for t in ring], color=GREY, lw=1)
for k in range(3):
    t = pi / 2 + 2 * pi * k / 3
    x, y = cos(t), sin(t)
    left.plot([0, x], [0, y], color=TEAL, lw=2)
    left.plot([0, -x], [0, -y], color=RUST, lw=1.4, ls=(0, (3, 2)))
    left.plot(x, y, 'o', color=TEAL, ms=9, zorder=3)
    left.plot(-x, -y, 'o', mfc='white', mec=RUST, mew=1.8, ms=8, zorder=3)
left.plot(1.72, 0.55, 'o', color=TEAL, ms=9)
left.text(1.95, 0.55, r'weight $(1+\tau)/3$', va='center', color=TEAL)
left.plot(1.72, -0.05, 'o', mfc='white', mec=RUST, mew=1.8, ms=8)
left.text(1.95, -0.05, r'weight $-\tau/3$', va='center', color=RUST)
left.text(1.62, -0.7, r'same energy for all $\tau\geq0$', va='center',
          color=NAVY)
left.set(xlim=(-1.2, 4.6), ylim=(-1.2, 1.2), aspect='equal')
left.axis('off')

counts = range(1, 11)
right.vlines(counts, 1 / (2 * pi), [energy(p) for p in counts], color=TEAL,
             lw=2)
right.plot(counts, [energy(p) for p in counts], 'o', color=NAVY, ms=6)
right.axhline(1 / (2 * pi), color=GREY, lw=1.2, ls=(0, (4, 3)))
right.text(10.45, 0.148, r'limit $1/(2\pi)$', ha='right', va='top',
           color='#5d6675')
for p, label in ((1, '1/2'), (2, '1/4'), (3, f'{energy(3):.3f}')):
    right.text(p + 0.18, energy(p) + 0.012, label, color=NAVY, va='bottom')
right.set(xlim=(0.5, 10.6), ylim=(0.1, 0.56), xticks=list(counts), yticks=[])
right.set_xlabel('number $p$ of positive weights', color=NAVY)
right.text(10.45, 0.45, 'least second moment $E_p$', ha='right', color=NAVY)
for side in ('top', 'right', 'left'):
    right.spines[side].set_visible(False)

fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.2, wspace=0.05)
fig.savefig(Path(__file__).with_name('simplex.png'), dpi=300)
