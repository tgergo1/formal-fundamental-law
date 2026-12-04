"""Small SVG helper used by figures.py. No dependencies beyond the standard library.

Every figure is a white card with a title, a subtitle, a body and a source line naming the Lean
theorems it illustrates. Colours follow one fixed scheme:

* the four majority types keep the same colour in every figure;
* red is used only for "the text gives no answer" (a gap), green only for "the text answers";
* everything else is ink and grey.
"""
from html import escape

FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"
INK = "#191919"
INK2 = "#666666"
GRID = "#e7e7e7"
AXIS = "#c2c2c2"
SURFACE = "#ffffff"
PLANE = "#f6f6f4"

# The four majority types (categorical slots 1-4, validated for colour-blind separation).
MAJ = {
    "twoThirdsAll": "#257de0",
    "twoThirdsPresent": "#f47230",
    "absolute": "#00b894",
    "simple": "#f2a600",
}
MAJ_NAME = {
    "twoThirdsAll": "Two-thirds of all MPs",
    "twoThirdsPresent": "Two-thirds of MPs present",
    "absolute": "More than half of all MPs",
    "simple": "More than half of MPs present",
}
MAJ_INK = {"twoThirdsAll": "#ffffff", "twoThirdsPresent": "#ffffff", "absolute": "#ffffff",
           "simple": "#0b0b0b"}
GAP = "#dc3c3d"       # the text gives no answer
GAP_BG = "#fdeeee"
OK = "#0aac23"        # the text answers
OK_BG = "#e9f7ec"
WARN = "#b97f00"
WARN_BG = "#fff4d6"
BLUE_BG = "#e8f1fc"
NEUTRAL = "#9c9c9c"
NEUTRAL_BG = "#f1f1ef"

_NARROW = set("iljI.,:;'|!()[]{} ft")
_MID = set("rszcJ-/\"*°")
_WIDE = set("mwMW@%—")


def tw(s, size=13, weight=400):
    """Approximate rendered width of a string in a system sans face."""
    w = 0.0
    for ch in str(s):
        if ch in _NARROW:
            w += 0.30
        elif ch in _MID:
            w += 0.46
        elif ch in _WIDE:
            w += 0.88
        elif ch.isupper():
            w += 0.68
        elif ch.isdigit():
            w += 0.58
        else:
            w += 0.555
    return w * size * (1.13 if weight >= 600 else 1.06)


def wrap_lines(s, width, size=13, weight=400):
    words, lines, cur = str(s).split(), [], ""
    for word in words:
        trial = (cur + " " + word).strip()
        if tw(trial, size, weight) <= width or not cur:
            cur = trial
        else:
            lines.append(cur)
            cur = word
    if cur:
        lines.append(cur)
    return lines


class Fig:
    def __init__(self, w, h, title, subtitle=None, source=None):
        self.w, self.h = w, h
        self.title, self.subtitle, self.source = title, subtitle, source
        self.out = []
        self.top = 96 if subtitle else 72

    # --- primitives -------------------------------------------------------
    def raw(self, s):
        self.out.append(s)

    def rect(self, x, y, w, h, fill="none", rx=0, stroke=None, sw=1, opacity=None, dash=None):
        a = f'<rect x="{x:.1f}" y="{y:.1f}" width="{max(w, 0):.1f}" height="{max(h, 0):.1f}" fill="{fill}"'
        if rx:
            a += f' rx="{rx}"'
        if stroke:
            a += f' stroke="{stroke}" stroke-width="{sw}"'
        if dash:
            a += f' stroke-dasharray="{dash}"'
        if opacity is not None:
            a += f' opacity="{opacity}"'
        self.out.append(a + "/>")

    def line(self, x1, y1, x2, y2, stroke=GRID, sw=1, dash=None, cap="butt"):
        a = (f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{stroke}" '
             f'stroke-width="{sw}" stroke-linecap="{cap}"')
        if dash:
            a += f' stroke-dasharray="{dash}"'
        self.out.append(a + "/>")

    def circle(self, x, y, r, fill, stroke=None, sw=2):
        a = f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}"'
        if stroke:
            a += f' stroke="{stroke}" stroke-width="{sw}"'
        self.out.append(a + "/>")

    def path(self, d, stroke=INK2, sw=1.5, fill="none", opacity=None, dash=None, marker=None):
        a = f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}" stroke-linejoin="round" stroke-linecap="round"'
        if opacity is not None:
            a += f' opacity="{opacity}"'
        if dash:
            a += f' stroke-dasharray="{dash}"'
        if marker:
            a += f' marker-end="url(#{marker})"'
        self.out.append(a + "/>")

    def text(self, x, y, s, size=13, fill=INK, weight=400, anchor="start", italic=False,
             spacing=None):
        a = (f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" '
             f'font-weight="{weight}" text-anchor="{anchor}"')
        if italic:
            a += ' font-style="italic"'
        if spacing:
            a += f' letter-spacing="{spacing}"'
        self.out.append(a + f">{escape(str(s))}</text>")

    def wrap(self, x, y, s, width, size=13, fill=INK, weight=400, lh=1.38, anchor="start",
             italic=False):
        """Draw wrapped text; return the y of the baseline after the last line."""
        for ln in wrap_lines(s, width, size, weight):
            self.text(x, y, ln, size, fill, weight, anchor, italic)
            y += size * lh
        return y

    def wrap_height(self, s, width, size=13, weight=400, lh=1.38):
        return len(wrap_lines(s, width, size, weight)) * size * lh

    def chip(self, x, y, label, fill, ink="#ffffff", size=11.5, pad=7, h=20, weight=600,
             stroke=None):
        """A rounded label; (x, y) is its top-left corner. Returns its width."""
        w = tw(label, size, weight) + 2 * pad
        self.rect(x, y, w, h, fill, rx=h / 2, stroke=stroke)
        self.text(x + w / 2, y + h / 2 + size * 0.36, label, size, ink, weight, "middle")
        return w

    def box(self, x, y, w, h, title, lines=(), fill=SURFACE, stroke=AXIS, title_size=13.5,
            size=12, ink=INK, sub=INK2, accent=None, center=False, sw=1.2):
        """A node of a diagram: bold title and wrapped secondary lines."""
        self.rect(x, y, w, h, fill, rx=8, stroke=stroke, sw=sw)
        if accent:
            self.rect(x, y + 6, 4, h - 12, accent, rx=2)
        tx = x + w / 2 if center else x + (16 if accent else 12)
        anchor = "middle" if center else "start"
        inner = w - (28 if accent else 24)
        ty = y + 9 + title_size
        ty = self.wrap(tx, ty, title, inner, title_size, ink, 600, 1.3, anchor)
        for ln in lines:
            ty = self.wrap(tx, ty + 1, ln, inner, size, sub, 400, 1.35, anchor)
        return ty

    def arrow(self, pts, color=INK2, sw=1.6, dash=None, head=True):
        d = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        mk = None
        if head:
            mk = {INK2: "arr", GAP: "arr-gap", MAJ["twoThirdsAll"]: "arr-blue",
                  MAJ["absolute"]: "arr-aqua", INK: "arr-ink", OK: "arr-ok"}.get(color, "arr")
        self.path(d, color, sw, dash=dash, marker=mk)

    def curve(self, x1, y1, x2, y2, color=INK2, sw=1.6, dash=None, head=True, bend=0.5,
              vertical=False):
        """A smooth S-curve between two points (horizontal by default)."""
        if vertical:
            my = y1 + (y2 - y1) * bend
            d = f"M{x1:.1f},{y1:.1f} C{x1:.1f},{my:.1f} {x2:.1f},{my:.1f} {x2:.1f},{y2:.1f}"
        else:
            mx = x1 + (x2 - x1) * bend
            d = f"M{x1:.1f},{y1:.1f} C{mx:.1f},{y1:.1f} {mx:.1f},{y2:.1f} {x2:.1f},{y2:.1f}"
        mk = None
        if head:
            mk = {INK2: "arr", GAP: "arr-gap", MAJ["twoThirdsAll"]: "arr-blue",
                  MAJ["absolute"]: "arr-aqua", INK: "arr-ink", OK: "arr-ok"}.get(color, "arr")
        self.path(d, color, sw, dash=dash, marker=mk)

    def mark_gap(self, x, y, r=7):
        """Status icon for 'the text gives no answer': a red disc with a cross."""
        self.circle(x, y, r, GAP)
        k = r * 0.42
        self.line(x - k, y - k, x + k, y + k, "#ffffff", 1.6, cap="round")
        self.line(x - k, y + k, x + k, y - k, "#ffffff", 1.6, cap="round")

    def mark_ok(self, x, y, r=7):
        """Status icon for 'the text answers': a green disc with a tick."""
        self.circle(x, y, r, OK)
        self.path(f"M{x - r * 0.45:.1f},{y:.1f} L{x - r * 0.1:.1f},{y + r * 0.38:.1f} "
                  f"L{x + r * 0.48:.1f},{y - r * 0.36:.1f}", "#ffffff", 1.6)

    def mark_auto(self, x, y, r=7):
        """Status icon for 'ends by itself': a grey-blue disc with a clock hand."""
        self.circle(x, y, r, MAJ["twoThirdsAll"])
        self.path(f"M{x:.1f},{y - r * 0.5:.1f} L{x:.1f},{y:.1f} L{x + r * 0.42:.1f},{y + r * 0.2:.1f}",
                  "#ffffff", 1.5)

    def close(self, y):
        """Set the height so that the body ends at y and the source line fits below it."""
        n = len(wrap_lines(self.source, self.w - 56, 11.5)) if self.source else 0
        self.h = int(y + (18 + 22 + 15 * n if n else 24))

    # --- output -----------------------------------------------------------
    def svg(self):
        def marker(mid, color):
            return (f'<marker id="{mid}" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="7" '
                    f'markerHeight="7" orient="auto-start-reverse"><path d="M0,1 L9,5 L0,9 z" '
                    f'fill="{color}"/></marker>')
        head = [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h}" '
            f'width="{self.w}" height="{self.h}" font-family="{FONT}" role="img" '
            f'aria-label="{escape(self.title)}">',
            f"<title>{escape(self.title)}</title>",
            "<defs>" + marker("arr", INK2) + marker("arr-gap", GAP) + marker("arr-ink", INK)
            + marker("arr-blue", MAJ["twoThirdsAll"]) + marker("arr-aqua", MAJ["absolute"])
            + marker("arr-ok", OK) + "</defs>",
            f'<rect x="0.5" y="0.5" width="{self.w - 1}" height="{self.h - 1}" rx="10" '
            f'fill="{SURFACE}" stroke="#dcdcdc"/>',
            f'<text x="28" y="42" font-size="21" font-weight="650" fill="{INK}">{escape(self.title)}</text>',
        ]
        if self.subtitle:
            y = 66
            for ln in wrap_lines(self.subtitle, self.w - 56, 14):
                head.append(f'<text x="28" y="{y}" font-size="14" fill="{INK2}">{escape(ln)}</text>')
                y += 19
        foot = []
        if self.source:
            lines = wrap_lines(self.source, self.w - 56, 11.5)
            y = self.h - 16 - 15 * (len(lines) - 1)
            foot.append(f'<line x1="28" y1="{y - 22}" x2="{self.w - 28}" y2="{y - 22}" stroke="{GRID}"/>')
            for ln in lines:
                foot.append(f'<text x="28" y="{y}" font-size="11.5" fill="{INK2}">{escape(ln)}</text>')
                y += 15
        return "\n".join(head + self.out + foot + ["</svg>"]) + "\n"

    def save(self, path):
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.svg())
