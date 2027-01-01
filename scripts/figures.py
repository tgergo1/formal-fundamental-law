#!/usr/bin/env python3
"""Draw the figures in docs/figures/ from docs/data/model.json.

    lake env lean --run scripts/Export.lean > docs/data/model.json
    python3 scripts/figures.py

The numbers and tables in the figures are read from the JSON file, which is produced by
evaluating the Lean definitions (scripts/Export.lean). Only the wording and the layout are
written here.
"""
import glob
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from figlib import *  # noqa: E402,F401,F403

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "docs", "figures")
D = json.load(open(os.path.join(ROOT, "docs", "data", "model.json"), encoding="utf-8"))
SEATS = D["seats"]
MAJ_ORDER = ["twoThirdsAll", "twoThirdsPresent", "absolute", "simple"]

DEC = {
    "amendFundamentalLaw": "Amend the Fundamental Law",
    "euTreaty": "Transfer powers to the EU",
    "cardinalLaw": "Cardinal law",
    "warOrPeace": "War situation, peace",
    "mpMandateLoss": "Strip an MP's mandate",
    "closedSitting": "Closed sitting",
    "standingOrders": "Standing orders",
    "electPresidentRound1": "Elect President, round 1",
    "presidentIncapacity": "Find President incapable",
    "startImpeachment": "Start removal of President",
    "electPrimeMinister": "Elect the Prime Minister",
    "pmIneligibility": "Find PM ineligible",
    "noConfidence": "Constructive no-confidence",
    "confidenceVote": "Confidence vote",
    "electConstitutionalJudge": "Constitutional Court member",
    "electOBHPresident": "Head of court administration",
    "electCuriaPresident": "President of the Kúria",
    "electProsecutorGeneral": "Prosecutor General",
    "electOmbudsman": "Commissioner for Fund. Rights",
    "euBorrowing": "Joint EU borrowing",
    "electAssetOfficeHead": "Asset Recovery Office head",
    "electAuditOfficePresident": "State Audit Office President",
    "declareStateOfWar": "Declare a state of war",
    "declareStateOfEmergency": "Declare a state of emergency",
    "extendStateOfEmergency": "Extend emergency by 30 days",
    "authoriseDangerExtension": "Extend a state of danger",
    "authoriseDangerDecrees": "Danger: overriding decrees",
    "ordinaryLaw": "Ordinary law, budget",
    "selfDissolution": "Parliament dissolves itself",
    "electSpeaker": "Elect the Speaker",
    "referLawToCourt": "Send own law to the Court",
    "orderReferendum": "Order a referendum",
    "findImpediment": "Find President impeded",
    "dissolveLocalCouncil": "Dissolve a local council",
    "repealSpecialOrderDecree": "Repeal special-order decree",
    "recogniseChurch": "Cooperation with a church",
}


def theorem_index():
    """name -> (file, line) for every theorem in the Lean sources."""
    idx = {}
    for path in sorted(glob.glob(os.path.join(ROOT, "FundamentalLaw", "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(path, ROOT)
        for i, ln in enumerate(open(path, encoding="utf-8"), 1):
            m = re.match(r"\s*(?:private\s+)?theorem\s+([A-Za-z0-9_.']+)", ln)
            if m:
                idx.setdefault(m.group(1), []).append((rel, i))
    return idx


THEOREMS = theorem_index()
N_THEOREMS = sum(len(v) for v in THEOREMS.values())


def save(fig, name):
    fig.save(os.path.join(OUT, name + ".svg"))
    print("wrote", name + ".svg", f"{fig.w}x{fig.h}")


# ---------------------------------------------------------------------------
# 0. Overview tiles
# ---------------------------------------------------------------------------
def fig_overview():
    c = D["census"]
    n_articles = sum(len(p) for p in D["coverage"])
    tiles = [
        (str(n_articles), "articles of the text", "numbered without gaps"),
        (str(c["provisions"]), "provisions", "articles, paragraphs and points"),
        (str(len(c["refs"])), "cross-references", "every one resolves"),
        (str(len(c["thresholdPhrases"])), "threshold phrases", "each matched to the model"),
        (str(N_THEOREMS), "theorems", "checked by the Lean kernel"),
        ("0", "sorry, added axioms", "nothing is assumed"),
    ]
    f = Fig(1000, 204, "The model at a glance")
    x, w = 28, 150
    for big, label, note in tiles:
        f.rect(x, 64, w, 116, PLANE, rx=8)
        f.text(x + 14, 106, big, 34, INK, 650)
        f.text(x + 14, 128, label, 12.5, INK, 600)
        f.wrap(x + 14, 146, note, w - 26, 11.5, INK2)
        x += w + 8.8
    save(f, "overview")


# ---------------------------------------------------------------------------
# 1. The four majorities
# ---------------------------------------------------------------------------
def fig_thresholds():
    decs = D["decisions"]
    by = {m: [d for d in decs if d["majority"] == m] for m in MAJ_ORDER}
    rule = {
        "twoThirdsAll": "at least 2/3 of the 199 seats",
        "twoThirdsPresent": "at least 2/3 of those in the chamber",
        "absolute": "more than half of the 199 seats",
        "simple": "more than half of those in the chamber (default, Art. 5(6))",
    }
    f = Fig(1000, 0, "How many votes each kind of decision needs",
            "Fewest yes votes that carry a decision in a 199-seat Parliament. The left end of each "
            "bar is a chamber with only the quorum of 100 present; the right end is a full house.",
            "Lean: Majority.passes, Decision.requires, cardinal_min_199, amendment_min_199, "
            "every_phrase_is_modelled, every_qualified_decision_is_in_text")
    ax0, ax1 = 318, 940
    sx = lambda v: ax0 + (ax1 - ax0) * v / SEATS
    y0 = 148
    rowh = 54
    # reference lines
    for v, lab in ((67, "67"), (100, "100"), (133, "133")):
        f.line(sx(v), y0 - 18, sx(v), y0 + 4 * rowh - 14, GRID)
        f.text(sx(v), y0 - 24, lab, 12, INK2, 600, "middle")
    f.text(sx(67), y0 - 40, "over a third", 11.5, INK2, anchor="middle")
    f.text(sx(100), y0 - 40, "over half", 11.5, INK2, anchor="middle")
    f.text(sx(133), y0 - 40, "two-thirds", 11.5, INK2, anchor="middle")
    for i, m in enumerate(MAJ_ORDER):
        y = y0 + i * rowh
        lo = by[m][0]["minYesHalfHouse"]
        hi = by[m][0]["minYesFullHouse"]
        assert all(d["minYesHalfHouse"] == lo and d["minYesFullHouse"] == hi for d in by[m])
        if lo is None:      # cannot pass at all with only 100 present
            lo = hi
        f.circle(36, y + 5, 6, MAJ[m])
        f.text(50, y + 10, MAJ_NAME[m], 14, INK, 600)
        f.text(50, y + 27, rule[m], 11.5, INK2)
        f.line(ax0, y + 8, ax1, y + 8, GRID)
        if hi > lo:
            f.rect(sx(lo), y + 3, sx(hi) - sx(lo), 10, MAJ[m], rx=5, opacity=0.35)
        f.circle(sx(lo), y + 8, 7, MAJ[m], SURFACE)
        f.circle(sx(hi), y + 8, 7, MAJ[m], SURFACE)
        if hi > lo:
            f.text(sx(lo) - 12, y + 12.5, str(lo), 13, INK, 650, "end")
            f.text(sx(hi) + 12, y + 12.5, str(hi), 13, INK, 650)
            f.text((sx(lo) + sx(hi)) / 2, y + 30, "depends on attendance", 11, INK2, anchor="middle")
        else:
            f.text(sx(hi) + 12, y + 12.5, str(hi), 13, INK, 650)
            f.text(sx(hi) + 12, y + 29, "whoever attends", 11, INK2)
    ya = y0 + 4 * rowh - 10
    f.line(ax0, ya, ax1, ya, AXIS)
    for v in (0, 50, 100, 150, 199):
        f.line(sx(v), ya, sx(v), ya + 5, AXIS)
        f.text(sx(v), ya + 19, str(v), 11.5, INK2, anchor="middle")
    f.text(ax1, ya + 36, "yes votes", 11.5, INK2, anchor="end")

    # the decisions under each rule
    yl = ya + 62
    f.text(28, yl, "Which decisions fall under which rule", 15, INK, 650)
    f.text(28, yl + 18, "All 36 decisions in the model, with the article that sets the threshold. "
           "Lean proves this list matches the wording of the text.", 12, INK2)
    colw = 236
    ytop = yl + 44
    maxrows = 0
    for i, m in enumerate(MAJ_ORDER):
        x = 28 + i * colw
        f.rect(x, ytop, colw - 12, 26, MAJ[m], rx=6)
        f.text(x + 10, ytop + 17.5, f"{MAJ_NAME[m]}", 11.8, MAJ_INK[m], 650)
        f.text(x + colw - 22, ytop + 17.5, str(len(by[m])), 12, MAJ_INK[m], 650, "end")
        yy = ytop + 46
        for d in by[m]:
            src = d["source"].replace(" with 5(6)", "").split(",")[0]
            f.text(x + 2, yy, src, 11.2, INK2, 600)
            f.text(x + 50, yy, DEC[d["name"]], 11.8, INK)
            yy += 17.5
        maxrows = max(maxrows, len(by[m]))
    f.close(ytop + 46 + maxrows * 17.5 - 8)
    save(f, "thresholds")


# ---------------------------------------------------------------------------
# 2. What a bloc of N seats can do
# ---------------------------------------------------------------------------
def fig_blocs():
    decs = D["decisions"]
    n = len(decs)
    alone = sum(d["passesWith100Alone"] for d in decs)
    full = sum(d["passesWith100FullHouse"] for d in decs)
    n23 = sum(d["majority"] == "twoThirdsAll" for d in decs)
    rows = [
        (40, "a fifth of all MPs", NEUTRAL,
         "Nominate a candidate for President (Art. 11(2)), table a no-confidence motion "
         "(21(1)), propose the President's removal (13(2))."),
        (50, "a quarter of all MPs", NEUTRAL,
         "Send any law to the Constitutional Court (24(2)e), and any amendment for a review "
         "of its procedure (24(5)b)."),
        (51, "voting yes, only 100 present", MAJ["simple"],
         "Pass an ordinary law or the budget, dissolve Parliament, find the President "
         "\"temporarily impeded\" so that the Speaker takes over."),
        (67, "voting yes, only 100 present", MAJ["twoThirdsPresent"],
         "Pass a cardinal law, rewrite the standing orders, strip an MP's mandate, authorise "
         "the Government to extend a state of danger."),
        (67, "attending and voting no", "#4a4a4a",
         f"Block all {n23} decisions that need two-thirds of all MPs, including every amendment "
         "and eight elections to office. Staying away does not block anything."),
        (100, "everyone present, the rest vote no", MAJ["absolute"],
         f"Carry {full} of the {n} modelled decisions: elect the Prime Minister and the Speaker, "
         "pass laws and budgets, and elect the President in the second round."),
        (100, "the other 99 stay away", MAJ["twoThirdsPresent"],
         f"Carry {alone} of {n}: everything above plus every decision that needs two-thirds of "
         "those present, such as cardinal laws."),
        (100, "staying away", "#4a4a4a",
         "Deny Parliament its quorum (Art. 5(5)). No smaller bloc can."),
        (133, "two-thirds of all MPs", MAJ["twoThirdsAll"],
         f"Carry all {n} of {n}: amend the Fundamental Law, declare a state of war, fill every "
         "office Parliament elects."),
    ]
    f = Fig(1000, 0, "What a bloc of MPs can do on its own",
            "Each row is proved for a 199-seat Parliament. The bar shows the bloc as a share of the "
            "chamber; dark bars are powers to block.",
            "Lean: minority_rights_199, tier_100_full_house, tier_100_boycott, tier_133, below_133, "
            "blocks_twoThirdsAll_iff, quorum_denial, absent_bloc_cannot_block_cardinal")
    y = 112
    tx0, tx1 = 250, 520
    for seats, cond, color, what in rows:
        h = max(48, f.wrap_height(what, 400, 12.8) + 14)
        f.text(28, y + 26, str(seats), 30, INK, 650)
        f.wrap(98, y + 16, cond, 140, 12, INK2)
        f.rect(tx0, y + 12, tx1 - tx0, 12, NEUTRAL_BG, rx=6)
        f.rect(tx0, y + 12, (tx1 - tx0) * seats / SEATS, 12, color, rx=6)
        f.wrap(552, y + 17, what, 400, 12.8, INK)
        y += h + 10
        f.line(28, y - 5, 972, y - 5, GRID)
    f.close(y - 12)
    save(f, "blocs")


# ---------------------------------------------------------------------------
# 3. The offices
# ---------------------------------------------------------------------------
OFFICE = {
    "president": "President of the Republic",
    "primeMinister": "Prime Minister",
    "minister": "Ministers",
    "speaker": "Speaker of Parliament",
    "ccMember": "Constitutional Court members (15)",
    "ccPresident": "President of the Const. Court",
    "curiaPresident": "President of the Kúria",
    "obhPresident": "Head of court administration (OBH)",
    "judge": "Judges",
    "prosecutorGeneral": "Prosecutor General",
    "ombudsman": "Commissioner for Fund. Rights",
    "ombudsmanDeputy": "Deputy commissioners",
    "auditOfficePresident": "State Audit Office President",
    "assetOfficeHead": "Asset Recovery Office head",
    "mnbGovernor": "Governor of the National Bank",
    "fiscalCouncilPresident": "Fiscal Council President",
    "regulatorHead": "Heads of regulators",
    "mp": "Members of Parliament",
    "mayor": "Mayors",
}


def fig_offices():
    offs = D["offices"]
    groups = [
        ("Within reach of a bare majority of 100", "directly, or through the President and the "
         "Prime Minister it elects",
         [o for o in offs if o["majorityCanFill"]]),
        ("Out of reach without two-thirds (133)", "67 MPs voting no can leave each of these "
         "empty, and the text names no stand-in",
         [o for o in offs if o["majority"] == "twoThirdsAll" and not o["majorityCanFill"]]),
        ("Filled by others", "", [o for o in offs if o["selection"] in ("peers", "voters")]),
    ]
    assert sum(len(g[2]) for g in groups) == len(offs)
    f = Fig(1000, 0, "The offices: who fills them, for how long, and who steps in",
            "One row per office that the Fundamental Law itself fills. Grey text means the text is "
            "silent; a cardinal law may say more.",
            "Lean: Offices.rules, within_reach_of_a_majority, out_of_reach_of_a_majority, "
            "blockable_offices_have_no_stand_in, president_gatekeeps, silent_on_reelection")
    X = {"office": 28, "chosen": 262, "nom": 488, "term": 598, "renew": 742, "vac": 852}
    y = 118
    for k, lab in (("office", "Office"), ("chosen", "Chosen by"), ("nom", "Nominee from"),
                   ("term", "Term"), ("renew", "Re-election"), ("vac", "If the office is empty")):
        f.text(X[k], y, lab, 11.5, INK2, 600)
    termx = lambda yrs: X["term"] + 100 * yrs / 12
    y += 10
    f.line(28, y, 972, y, AXIS)
    sel = {
        "presidentAlone": "President alone",
        "presidentCountersigned": "President, countersigned",
        "primeMinister": "Prime Minister",
        "peers": "The Court's own members",
        "voters": "Voters",
    }
    prop = {"president": "President", "primeMinister": "Prime Minister",
            "fifthOfMPs": "a fifth of MPs", "unspecified": "not said"}
    renew = {"banned": "no", "once": "once", "unlimited": "yes", "silent": "not said"}
    stand = {"speaker": "Speaker (14(1))", "caretakerOrDeputy": "caretaker (22)",
             "incumbentStays": "incumbent (35(3))", "deputySpeaker": "deputy (14(3))"}
    for title, note, rows in groups:
        y += 40
        f.text(28, y, title, 14, INK, 650)
        if note:
            f.text(28 + tw(title, 14, 650) + 12, y, note, 12, INK2)
        y += 12
        f.line(termx(4), y + 8, termx(4), y + 9 + 27 * len(rows), "#b9d3f3", 1.5)
        for o in rows:
            y += 27
            f.text(X["office"], y, OFFICE[o["name"]], 12.5, INK, 500)
            if o["selection"] == "parliament":
                m = o["majority"]
                lab = {"twoThirdsAll": "Parliament: two-thirds of all",
                       "absolute": "Parliament: over half of all",
                       "simple": "Parliament: simple majority"}[m]
                if o["name"] == "president":
                    lab = "Parliament: 2/3, then plurality"
                f.chip(X["chosen"], y - 14.5, lab, MAJ[m], MAJ_INK[m], 11.2)
            else:
                f.chip(X["chosen"], y - 14.5, sel[o["selection"]], NEUTRAL_BG, INK, 11.2, weight=500)
            p = o["proposer"]
            f.text(X["nom"], y, prop[p], 12.2, INK2 if p == "unspecified" else INK,
                   400 if p == "unspecified" else 600)
            if o["termYears"]:
                f.rect(X["term"], y - 9, 100 * o["termYears"] / 12, 9, "#8a8a8a", rx=2)
                f.text(max(termx(o["termYears"]), termx(4)) + 6, y, f'{o["termYears"]} y', 11.8, INK)
            else:
                f.text(X["term"], y, "none", 11.8, INK2)
            r = o["renewal"]
            if r == "otherLimit":
                txt = {"primeMinister": "8 years in all", "mp": "3 elections"}[o["name"]]
                f.text(X["renew"], y, txt, 12.2, INK, 600)
            else:
                f.text(X["renew"], y, renew[r], 12.2, INK2 if r == "silent" else INK,
                       400 if r == "silent" else 600)
            s = o["standIn"]
            if s == "notInFundamentalLaw":
                if o["majority"] == "twoThirdsAll":
                    f.mark_gap(X["vac"] + 7, y - 4.5, 6.5)
                    f.text(X["vac"] + 20, y, "nobody named", 12.2, INK, 600)
                else:
                    f.text(X["vac"], y, "not said", 12.2, INK2)
            else:
                f.mark_ok(X["vac"] + 7, y - 4.5, 6.5)
                f.text(X["vac"] + 20, y, stand[s], 12.2, INK)
            f.line(28, y + 9, 972, y + 9, GRID)
    f.text(termx(4), y + 26, "4 y: one Parliament", 11, INK2, anchor="middle")
    f.close(y + 36)
    save(f, "offices")




# ---------------------------------------------------------------------------
# helpers for diagrams
# ---------------------------------------------------------------------------
def group(f, x, y, w, title, chips, fill=SURFACE, stroke=AXIS, chip_fill=NEUTRAL_BG,
          chip_ink=INK, note=None, title_ink=INK):
    """A framed group with a small heading and a row of chips. Returns its height."""
    # measure
    cx, cy, rows = x + 12, y + 32, 1
    pos = []
    for c in chips:
        cw = tw(c, 11.8, 500) + 16
        if cx + cw > x + w - 10 and cx > x + 12:
            cx, cy, rows = x + 12, cy + 26, rows + 1
        pos.append((cx, cy, c))
        cx += cw + 6
    h = 32 + rows * 26 + (4 if not note else 4 + f.wrap_height(note, w - 24, 11.5) + 2)
    f.rect(x, y, w, h, fill, rx=8, stroke=stroke, sw=1.2)
    f.text(x + 12, y + 20, title, 12.2, title_ink, 650)
    for px, py, c in pos:
        f.chip(px, py, c, chip_fill, chip_ink, 11.8, pad=8, h=21, weight=500)
    if note:
        f.wrap(x + 12, y + 32 + rows * 26 + 12, note, w - 24, 11.5, INK2)
    return h


# ---------------------------------------------------------------------------
# 4. The power map
# ---------------------------------------------------------------------------
def fig_powermap():
    offs = {o["name"]: o for o in D["offices"]}
    pw = {p["name"]: p for p in D["powers"]}
    # consistency with the model
    assert offs["president"]["majorityCanFill"] and offs["judge"]["selection"] == "presidentAlone"
    assert offs["fiscalCouncilPresident"]["selection"] == "presidentAlone"
    assert offs["minister"]["selection"] == "presidentCountersigned" == offs["mnbGovernor"]["selection"]
    assert offs["regulatorHead"]["selection"] == "primeMinister"
    nominated = [o["name"] for o in D["offices"]
                 if o["majority"] == "twoThirdsAll" and o["proposer"] == "president"]
    others = [o["name"] for o in D["offices"]
              if o["majority"] == "twoThirdsAll" and o["proposer"] != "president"
              and o["name"] != "president"]
    assert len(nominated) == 4 and len(others) == 4
    checks = ["dissolveParliament", "referOrReturnLaw", "nominate", "setElectionDates",
              "conveneConstituentSitting", "specialOrderDecisions", "individualPardon"]
    assert all(not pw[c]["countersign"] for c in checks)

    f = Fig(1000, 0, "Who fills what: the reach of 100 votes and of 133",
            "A bare majority elects the Speaker, the Prime Minister and, in the second round, the "
            "President. Through them it reaches every appointment in the upper half. Only the "
            "lower half needs two-thirds.",
            "Lean: within_reach_of_a_majority, out_of_reach_of_a_majority, dividing_line, "
            "plurality_elects_president, president_gatekeeps, double_lock, "
            "checks_need_no_countersignature, blockable_offices_have_no_stand_in")
    A0, A1 = 112, 450
    B0 = 462
    f.rect(16, A0, 968, A1 - A0, "#f2faf7", rx=10)
    f.text(32, A0 + 22, "WITHIN REACH OF A BARE MAJORITY", 11, "#00795f", 700, spacing="0.6")
    f.text(32, B0 + 22, "NEEDS TWO-THIRDS OF ALL MPs", 11, "#1757ac", 700, spacing="0.6")

    # sources
    f.rect(32, 232, 150, 78, SURFACE, rx=8, stroke=MAJ["absolute"], sw=2)
    f.text(107, 266, "100 votes", 21, INK, 650, "middle")
    f.text(107, 286, "of 199", 12, INK2, anchor="middle")
    f.rect(32, 528, 150, 78, SURFACE, rx=8, stroke=MAJ["twoThirdsAll"], sw=2)
    f.text(107, 562, "133 votes", 21, INK, 650, "middle")
    f.text(107, 582, "of 199", 12, INK2, anchor="middle")

    # column 2
    c2x, c2w = 250, 190
    f.box(c2x, 140, c2w, 54, "Speaker", ["by a simple majority"], accent=MAJ["simple"])
    f.box(c2x, 236, c2w, 70, "President of the Republic",
          ["two-thirds in round 1,", "a plurality in round 2"], accent=MAJ["twoThirdsAll"])
    f.box(c2x, 352, 150, 70, "Prime Minister",
          ["over half of all MPs,", "100 of 199"], accent=MAJ["absolute"])
    f.curve(182, 256, c2x - 4, 165, MAJ["absolute"], 1.8)
    f.curve(182, 271, c2x - 4, 271, MAJ["absolute"], 1.8)
    f.curve(182, 286, c2x - 4, 387, MAJ["absolute"], 1.8)
    # Speaker stands in for the President; President nominates the PM
    f.arrow([(300, 194), (300, 232)], INK2, 1.5, dash="5 4")
    f.text(308, 218, "stands in if vacant", 11, INK2)
    f.arrow([(300, 306), (300, 348)], INK, 1.6)
    f.text(308, 326, "nominates the only", 11, INK)
    f.text(308, 339, "possible candidate", 11, INK)

    # column 3: what the President and the Prime Minister reach
    gx, gw = 540, 428
    y = 126
    h1 = group(f, gx, y, gw, "The President appoints alone",
               ["Judges", "Fiscal Council President"])
    f.curve(c2x + c2w, 256, gx - 4, y + h1 / 2, INK2)
    y += h1 + 10
    h2 = group(f, gx, y, gw, "The President appoints, the Government countersigns",
               ["Ministers (the PM proposes)", "Governor of the National Bank"])
    f.curve(c2x + c2w, 268, gx - 4, y + h2 / 2, INK2)
    y += h2 + 10
    h3 = group(f, gx, y, gw, "The President's own checks, no countersignature needed",
               ["dissolve Parliament", "return or refer a law", "set election dates",
                "convene the new Parliament", "special-legal-order decisions", "pardon"])
    f.curve(c2x + c2w, 282, gx - 4, y + h3 / 2, INK2)
    y += h3 + 10
    h4 = group(f, gx, y, gw, "The Prime Minister appoints", ["Heads of regulators"])
    f.curve(c2x + 150, 387, gx - 4, y + h4 / 2, INK2)

    # lower half
    y = B0 + 34
    h5 = group(f, gx, y, gw, "Parliament elects, but only the President's nominee",
               [OFFICE[n] for n in nominated], chip_fill=MAJ["twoThirdsAll"], chip_ink="#ffffff")
    f.curve(182, 558, gx - 4, y + h5 / 2, MAJ["twoThirdsAll"], 1.8)
    # the President's nomination reaches down into the two-thirds half
    f.arrow([(424, 306), (424, y + h5 / 2 - 14), (gx - 4, y + h5 / 2 - 14)], INK, 1.6)
    f.text(432, y - 16, "nominates", 11, INK)
    y2 = y + h5 + 10
    h6 = group(f, gx, y2, gw, "Parliament elects, no nominator named in the text",
               [OFFICE[n] for n in others], chip_fill=MAJ["twoThirdsAll"], chip_ink="#ffffff")
    f.curve(182, 576, gx - 4, y2 + h6 / 2, MAJ["twoThirdsAll"], 1.8)
    # the gap
    y3 = y2 + h6 + 10
    f.rect(gx, y3, gw, 46, GAP_BG, rx=8)
    f.mark_gap(gx + 20, y3 + 23, 7.5)
    f.text(gx + 36, y3 + 19, "No stand-in is named for any of the eight", 12.2, INK, 650)
    f.text(gx + 36, y3 + 35, "67 MPs who attend and vote no can leave them empty.", 11.8, INK)
    f.rect(16, B0, 968, y3 + 46 + 14 - B0, BLUE_BG, rx=10)
    f.out.insert(1, f.out.pop())   # draw the band behind everything else
    f.close(y3 + 46 + 14)
    save(f, "powermap")


# ---------------------------------------------------------------------------
# 5. A law on the President's desk
# ---------------------------------------------------------------------------
def fig_legislation():
    seqs = {tuple(s["actions"]): s["days"] for s in D["legislation"]["fresh"]}
    after = {tuple(s["actions"]) for s in D["legislation"]["afterParliamentReview"]}
    paths = [
        ((), "A", "Signs", "Art. 6(3)", [("S", 5), ("P", 5)]),
        (("referSubstantive",), "B", "Sends it to the Court on substance", "Art. 6(4)",
         [("S", 5), ("P", 5), ("C", 30)]),
        (("returnToParliament",), "C", "Returns it to Parliament, once", "Art. 6(5)",
         [("S", 5), ("P", 5), ("R", 0), ("S", 5), ("P", 5)]),
        (("returnToParliament", "referProcedural"), "D",
         "Returns it, then asks the Court to check the procedure", "Art. 6(5), 6(9)",
         [("S", 5), ("P", 5), ("R", 0), ("S", 5), ("P", 5), ("C", 30)]),
    ]
    assert set(seqs) == {p[0] for p in paths}, "the model allows exactly these four courses"
    for key, *_rest, segs in paths:
        assert sum(d for _, d in segs) == seqs[key]
    f = Fig(1000, 0, "A law on the President's desk: four lawful paths, at most 50 days",
            "The President can delay a law but cannot stop it. Lean proves these are the only four "
            "courses of action and that the days outside Parliament's own hands never exceed 50.",
            "Lean: lawful_sequences, president_at_most_two_interventions, "
            "president_and_court_delay_at_most_50_days, referral_forecloses_veto, "
            "at_most_two_after_parliament_review")
    x0, ppd, gapw = 330, 8.6, 70
    col = {"S": "#bdbdbd", "P": "#4a4a4a", "C": "#8a8a8a"}
    y = 150
    for key, letter, name, art, segs in paths:
        f.circle(42, y + 8, 13, INK)
        f.text(42, y + 13, letter, 13, "#ffffff", 700, "middle")
        f.wrap(64, y + 5, name, 240, 13, INK, 600)
        f.text(64, y + 5 + f.wrap_height(name, 240, 13, 600) + 2, art, 11.5, INK2)
        x = x0
        for kind, days in segs:
            if kind == "R":
                f.path(f"M{x + 4:.1f},{y + 9:.1f} h8 l5,-7 l8,14 l8,-14 l8,14 l5,-7 h{gapw - 46}",
                       AXIS, 1.5)
                f.text(x + gapw / 2, y + 32, "Parliament", 10.5, INK2, anchor="middle")
                f.text(x + gapw / 2, y + 44, "adopts it again", 10.5, INK2, anchor="middle")
                x += gapw
                continue
            w = days * ppd
            f.rect(x + 1, y, w - 2, 18, col[kind], rx=3)
            lab = {"S": "5", "P": "5", "C": "Court: 30 days"}[kind]
            f.text(x + w / 2, y + 13, lab, 11, "#ffffff" if kind != "S" else "#0b0b0b", 600, "middle")
            x += w
        f.text(x + 12, y + 14, "signs" if not key else "must sign", 12, INK, 600)
        f.text(972, y + 14, f"{seqs[key]} days", 14, INK, 650, "end")
        if key not in after:
            f.text(64, y + 5 + f.wrap_height(name, 240, 13, 600) + 17,
                   "closed if Parliament had the law reviewed first", 10.8, INK2, italic=True)
        y += 74
        f.line(28, y - 20, 972, y - 20, GRID)
    # legend
    ly = y + 2
    f.rect(330, ly, 22, 12, col["S"], rx=3)
    f.text(358, ly + 10.5, "Speaker signs (5 days)", 11.5, INK2)
    f.rect(510, ly, 22, 12, col["P"], rx=3)
    f.text(538, ly + 10.5, "President decides (5 days)", 11.5, INK2)
    f.rect(712, ly, 22, 12, col["C"], rx=3)
    f.text(740, ly + 10.5, "Constitutional Court (30 days)", 11.5, INK2)
    f.text(28, ly + 10.5, "Days counted from adoption", 11.5, INK2)
    f.close(ly + 22)
    save(f, "legislation")


# ---------------------------------------------------------------------------
# 6. Electing the President, and who acts when there is none
# ---------------------------------------------------------------------------
def fig_president():
    succ = D["succession"]

    def who(in_office, impeded, suspended, speaker, reading):
        for s in succ:
            if (s["inOffice"], s["impeded"], s["suspended"], s["speakerAvailable"]) == \
                    (in_office, impeded, suspended, speaker):
                return s[reading]
        raise KeyError

    f = Fig(1000, 0, "The President: a two-thirds election with a plurality fallback",
            "Top: how the President is elected (Art. 10 and 11). Bottom: who holds the President's "
            "powers in each situation (Art. 13(4) and 14), under the two possible readings of the text.",
            "Lean: at_most_five_candidates, plurality_elects_president, round2_single_vote, "
            "round2_tie_fails, vacancy_can_persist, gap_speaker_unavailable, gap_during_removal, "
            "no_gap_under_generous_reading, suspension_has_no_time_limit, impediment_cheaper_than_removal")
    # --- election flow
    f.box(28, 124, 214, 100, "Nomination",
          ["Each candidate needs a fifth of all MPs: 40 of 199.", "So at most 5 candidates."])
    f.box(304, 124, 214, 100, "Round 1",
          ["Elected with two-thirds of all MPs: 133 votes."], accent=MAJ["twoThirdsAll"])
    f.box(304, 276, 214, 118, "Round 2",
          ["The two leading candidates. More valid votes wins, with no minimum:",
           "100 beat 99, and 1 beats 0."], accent=MAJ["simple"])
    f.rect(760, 124, 212, 100, BLUE_BG, rx=8, stroke=MAJ["twoThirdsAll"], sw=1.5)
    f.text(866, 160, "President elected", 15, INK, 650, "middle")
    f.text(866, 180, "5 years, re-electable once", 12, INK2, anchor="middle")
    f.text(866, 197, "takes office on the 8th day", 12, INK2, anchor="middle")
    f.arrow([(242, 174), (300, 174)], INK2)
    f.arrow([(518, 160), (756, 160)], INK2)
    f.text(637, 152, "133 or more", 12, INK, 600, "middle")
    f.arrow([(411, 224), (411, 272)], INK2)
    f.text(421, 252, "nobody reaches 133", 12, INK, 600)
    f.curve(518, 335, 866, 228, INK2, bend=0.9)
    f.text(548, 319, "a plurality is enough", 12, INK, 600)
    # tie loop
    f.arrow([(304, 345), (135, 345), (135, 228)], INK2, dash="5 4")
    f.text(146, 339, "tie: start again,", 11.5, INK2)
    f.text(146, 366, "no limit on repeats", 11.5, INK2)
    # callouts
    f.rect(600, 366, 372, 48, PLANE, rx=8)
    f.text(614, 386, "The two-thirds rule is only a first try.", 12.5, INK, 650)
    f.text(614, 403, "A bare majority of 100 elects the President alone.", 12, INK)
    f.rect(28, 410, 372, 48, GAP_BG, rx=8)
    f.mark_gap(46, 434, 7.5)
    f.text(62, 429, "If fewer than 40 MPs will nominate, no election", 12, INK, 600)
    f.text(62, 445, "can be held, and the Speaker keeps acting.", 12, INK)

    # --- succession matrix
    y = 500
    f.text(28, y, "Who holds the President's powers?", 15, INK, 650)
    y += 30
    cols = [(330, "Speaker can act,"), (550, "Speaker can act,"), (770, "Speaker cannot act")]
    subs = ["literal reading of Art. 14(1)", "suspension read as impediment", "either reading"]
    for (cx, lab), sub in zip(cols, subs):
        f.text(cx, y, lab, 11.8, INK, 600)
        f.text(cx, y + 15, sub, 11.5, INK2)
    y += 26
    f.line(28, y, 972, y, AXIS)
    rows = [
        ("In office and able to act", "", (True, False, False)),
        ("Temporarily impeded", "found by a simple majority, Art. 14(2)", (True, True, False)),
        ("Removal proceedings pending", "started by 133 MPs; no deadline for the Court, Art. 13",
         (True, False, True)),
        ("Office vacant", "death, resignation, removal, end of term", (False, False, False)),
    ]
    names = {"president": "President", "speaker": "Speaker", None: "nobody"}
    for title, note, key in rows:
        y += 46
        f.text(28, y - 12, title, 13, INK, 600)
        if note:
            f.text(28, y + 4, note, 11.2, INK2)
        a = who(*key, True, "literal")
        b = who(*key, True, "generous")
        c1 = who(*key, False, "literal")
        c2 = who(*key, False, "generous")
        assert c1 == c2
        for (cx, _), v in zip(cols, (a, b, c1)):
            if v is None:
                f.mark_gap(cx + 8, y - 9, 7.5)
                f.text(cx + 22, y - 4.5, "nobody", 13, INK, 650)
            else:
                f.mark_ok(cx + 8, y - 9, 7.5)
                f.text(cx + 22, y - 4.5, names[v], 13, INK)
        f.line(28, y + 14, 972, y + 14, GRID)
    f.close(y + 16)
    save(f, "president")


# ---------------------------------------------------------------------------
# 7. Forming a Government
# ---------------------------------------------------------------------------
def fig_formation():
    f = Fig(1000, 0, "Forming a Government: the President's nominee or a new election",
            "Parliament can vote only on the person the President proposes (Art. 16(3)). A President "
            "who keeps proposing someone Parliament rejects meets every deadline and gains the "
            "right to dissolve Parliament on day 41.",
            "Lean: prime_minister_is_a_nominee, president_can_force_dissolution, "
            "forced_dissolution_is_lawful, dissolution_only_on_triggers, "
            "parliament_names_pm_only_by_no_confidence")
    x0, ppd = 250, 14.4
    X = lambda d: x0 + d * ppd
    # axis
    ya = 372
    f.line(X(0), ya, X(45), ya, AXIS)
    for d in (0, 15, 30, 40, 45):
        f.line(X(d), ya, X(d), ya + 5, AXIS)
        f.text(X(d), ya + 19, f"day {d}", 11.5, INK2, anchor="middle")
    f.text(X(45), ya + 36, "days since the first proposal", 11.5, INK2, anchor="end")
    # track 1
    y1 = 160
    f.text(28, y1 - 6, "Parliament accepts", 13.5, INK, 650)
    f.text(28, y1 + 11, "the usual course", 11.5, INK2)
    f.line(X(0), y1, X(8), y1, MAJ["absolute"], 3, cap="round")
    f.circle(X(0), y1, 7, INK, SURFACE)
    f.text(X(0), y1 - 16, "President proposes", 11.5, INK, anchor="middle")
    f.mark_ok(X(8), y1, 9)
    f.text(X(8) + 16, y1 - 3, "Prime Minister elected", 12.5, INK, 650)
    f.text(X(8) + 16, y1 + 13, "over half of all MPs: 100 of 199", 11.5, INK2)
    # track 2
    y2 = 290
    f.text(28, y2 - 6, "Parliament rejects", 13.5, INK, 650)
    f.text(28, y2 + 11, "three nominees in a row", 11.5, INK2)
    f.line(X(0), y2, X(41), y2, AXIS, 3, cap="round")
    for d, n in ((0, "1st"), (15, "2nd"), (30, "3rd")):
        f.circle(X(d), y2, 7, INK, SURFACE)
        f.text(X(d), y2 - 34, f"{n} proposal", 11.5, INK, 600, "middle")
        f.text(X(d), y2 - 19, "rejected", 11.5, INK2, anchor="middle")
    for a, b in ((0, 15), (15, 30)):
        f.path(f"M{X(a) + 10:.1f},{y2 + 20} v6 H{X(b) - 10:.1f} v-6", INK2, 1.2)
        f.text((X(a) + X(b)) / 2, y2 + 42, "new name within 15 days", 11, INK2, anchor="middle")
    f.line(X(40), 120, X(40), ya, GRID, 1.5)
    f.text(X(40) - 6, 132, "40-day limit, Art. 3(3)a", 11.5, INK2, anchor="end")
    f.circle(X(41), y2, 9, GAP)
    f.text(X(41), y2 + 4.5, "!", 13, "#ffffff", 700, "middle")
    f.text(X(41) + 16, y2 - 22, "Day 41: the", 12.5, INK, 650)
    f.text(X(41) + 16, y2 - 6, "President may", 12.5, INK, 650)
    f.text(X(41) + 16, y2 + 10, "dissolve", 12.5, INK, 650)
    f.text(X(41) + 16, y2 + 26, "Parliament", 12.5, INK, 650)
    # notes
    yn = ya + 56
    notes = [
        ("No vote on Parliament's own candidate",
         "In a formation round the chamber can only say yes or no to the nominee. It names a "
         "Prime Minister itself only through a constructive no-confidence motion (Art. 21)."),
        ("The Speaker holds this power too",
         "While the presidency is vacant the Speaker exercises every power of the President "
         "(Art. 14(1)), nominations and dissolution included."),
        ("Only two triggers for dissolution",
         "This one, and no budget by 31 March (Art. 3(3)b). The President has no free choice, "
         "and none at all in a state of war or emergency (Art. 55(1))."),
    ]
    w = 304
    hmax = max(f.wrap_height(t, w - 28, 11.8) for _, t in notes) + 46
    for i, (h, t) in enumerate(notes):
        x = 28 + i * (w + 16)
        f.rect(x, yn, w, hmax, PLANE, rx=8)
        f.text(x + 14, yn + 24, h, 12.8, INK, 650)
        f.wrap(x + 14, yn + 44, t, w - 28, 11.8, INK2)
    f.close(yn + hmax)
    save(f, "formation")


# ---------------------------------------------------------------------------
# 8. Amending the Fundamental Law
# ---------------------------------------------------------------------------
def fig_amendment():
    d = {x["name"]: x for x in D["decisions"]}["amendFundamentalLaw"]
    assert d["minYesFullHouse"] == 133 and d["majority"] == "twoThirdsAll"
    f = Fig(1000, 0, "Amending the Fundamental Law: one vote of 133, checked for procedure only",
            "Nobody outside Parliament takes part, and no court can look at the content. Lean proves "
            "that a procedurally valid amendment enters into force whatever the President or any "
            "petitioner does.",
            "Lean: only_parliament_adopts, two_thirds_can_enact_anything, valid_amendment_unstoppable, "
            "court_blind_to_content, defects_cured_by_silence, override, path_to_single_actor, "
            "two_thirds_can_override_a_referendum")
    y, h = 126, 104
    f.box(28, y, 186, h, "1  Proposal", ["President, Government, a committee or any MP.",
                                          "Not the electorate."])
    f.box(242, y, 150, h, "2  Vote", ["Two-thirds of all MPs: 133 of 199."],
          accent=MAJ["twoThirdsAll"])
    f.box(420, y, 128, h, "3  Speaker", ["signs within 5 days"])
    f.box(576, y, 192, h, "4  President", ["signs within 5 days.", "No veto: may only ask the "
                                            "Court to check the procedure."])
    f.rect(800, y, 172, h, MAJ["twoThirdsAll"], rx=8)
    f.text(886, y + 46, "In force", 17, "#ffffff", 650, "middle")
    f.text(886, y + 68, "whatever it says", 12.5, "#ffffff", anchor="middle")
    for a, b in ((214, 242), (392, 420), (548, 576), (768, 800)):
        f.arrow([(a + 2, y + h / 2), (b - 3, y + h / 2)], INK2)
    # court
    cy = 286
    f.box(540, cy, 264, 92, "Constitutional Court",
          ["looks at the procedure only, never at the content (Art. 24(5)). 30 days."])
    f.arrow([(672, y + h), (672, cy - 3)], INK2)
    f.text(680, y + h + 34, "refers", 11.5, INK2)
    f.arrow([(804, cy + 30), (886, cy + 30), (886, y + h + 3)], INK2)
    f.text(894, cy + 2, "procedure", 11.5, INK2)
    f.text(894, cy + 17, "kept:", 11.5, INK2)
    f.text(894, cy + 32, "must sign", 11.5, INK, 600)
    f.arrow([(540, cy + 46), (317, cy + 46), (317, y + h + 3)], INK2)
    f.text(328, cy + 38, "procedure broken: back to Parliament", 11.5, INK2)
    # what is missing
    f.rect(28, cy + 76, 400, 74, GAP_BG, rx=8)
    f.mark_gap(46, cy + 98, 7.5)
    f.text(62, cy + 102, "What the text does not have", 12.8, INK, 650)
    f.wrap(44, cy + 121, "No referendum on an amendment (Art. 8(3)a), no unamendable clause, and "
           "no review of content by any court.", 372, 11.8, INK)
    # after promulgation
    f.rect(540, cy + 108, 432, 62, PLANE, rx=8)
    f.text(554, cy + 130, "After promulgation", 12.8, INK, 650)
    f.wrap(554, cy + 148, "The Government, 50 MPs or four officeholders may ask for the same "
           "procedural check within 30 days. After that, defects are cured.", 404, 11.5, INK2)

    # two consequences
    y2 = cy + 208
    f.line(28, y2 - 18, 972, y2 - 18, GRID)

    def chain(x, y, title, steps, w, colors):
        f.text(x, y, title, 14, INK, 650)
        bx = x
        for i, (s, c) in enumerate(zip(steps, colors)):
            hh = 76
            f.rect(bx, y + 16, w, hh, c or SURFACE, rx=8, stroke=None if c else AXIS, sw=1.2)
            f.wrap(bx + 10, y + 36, s, w - 18, 11.8, "#ffffff" if c == MAJ["twoThirdsAll"] else INK)
            if i < len(steps) - 1:
                f.arrow([(bx + w + 2, y + 16 + hh / 2), (bx + w + 15, y + 16 + hh / 2)], INK2)
            bx += w + 18

    chain(28, y2 + 8, "The override pattern",
          ["The Court annuls a statute for its content.",
           "133 MPs write the same content into the Fundamental Law.",
           "The Court may now check only the procedure."],
          138, [None, MAJ["twoThirdsAll"], GAP_BG])
    chain(510, y2 + 8, "The amendment rule can amend itself",
          ["Today: 133 of 199 votes.", "Step 1: 133 votes rewrite Art. S.",
           "New rule: one MP is enough.", "Step 2: one vote changes anything."],
          102, [None, MAJ["twoThirdsAll"], None, GAP_BG])
    f.close(y2 + 8 + 16 + 76 + 6)
    save(f, "amendment")


# ---------------------------------------------------------------------------
# 9. The special legal order
# ---------------------------------------------------------------------------
def fig_special_order():
    so = {r["regime"]: r for r in D["specialOrder"]}
    assert not so["war"]["electionsAllowed"] and not so["emergency"]["electionsAllowed"]
    assert so["danger"]["electionsAllowed"]
    assert so["war"]["decreesOverrideWithoutVote"] and not so["danger"]["decreesOverrideWithoutVote"]
    f = Fig(1000, 0, "The special legal order: how often Parliament must vote",
            "Each row is a lawful course of events over 120 days. A dot is a vote of Parliament; a "
            "square is the Government acting alone.",
            "Lean: war_suspends_elections_indefinitely, term_unbounded, emergency_period_bounded, "
            "danger_one_authorisation, danger_redeclaration, danger_keeps_elections, "
            "initiation_gives_sixty_days, president_can_declare_war, each_of_three_can_stop_it, "
            "three_people_when_presidency_vacant")
    x0, ppd = 300, 5.2
    X = lambda d: x0 + d * ppd
    BAND = "#d9d9d6"
    y = 150
    for d in (0, 30, 60, 90, 120):
        f.line(X(d), y - 26, X(d), y + 5 * 84 - 38, GRID)
        f.text(X(d), y - 32, f"day {d}", 11.2, INK2, anchor="middle")

    def label(y, name, hun, note):
        f.text(28, y - 4, name, 13.5, INK, 650)
        f.text(28, y + 12, hun, 11.2, INK2, italic=True)
        f.wrap(28, y + 28, note, 250, 11.2, INK2)

    def vote(x, y, m):
        f.circle(x, y, 7.5, MAJ[m], SURFACE)

    def gov(x, y):
        f.rect(x - 6.5, y - 6.5, 13, 13, INK, rx=2, stroke=SURFACE, sw=2)

    def tag(x, y, text, bad):
        if bad:
            f.chip(x, y, text, "#4a4a4a", "#ffffff", 11)
        else:
            f.chip(x, y, text, NEUTRAL_BG, INK, 11, weight=500)

    # war
    label(y, "State of war", "hadiállapot, Art. 49", "one vote of 133, then no end date")
    f.rect(X(0), y - 6, X(126) - X(0), 12, BAND, rx=6)
    f.path(f"M{X(126):.1f},{y:.1f} h14", BAND, 12)
    f.arrow([(X(127), y), (X(131), y)], INK2, 1.5)
    vote(X(0), y, "twoThirdsAll")
    tag(X(34), y + 14, "no general election while it lasts", True)
    # emergency
    y += 84
    label(y, "State of emergency", "szükségállapot, Art. 50", "133 votes again every 30 days")
    for d in (0, 30, 60, 90):
        f.rect(X(d) + 2, y - 6, X(30) - X(0) - 4, 12, BAND, rx=6)
        vote(X(d), y, "twoThirdsAll")
    vote(X(120), y, "twoThirdsAll")
    tag(X(34), y + 14, "no general election while it lasts", True)
    # danger
    y += 84
    label(y, "State of danger", "veszélyhelyzet, Art. 51",
          "the Government alone for 30 days, then one authorisation")
    f.rect(X(0), y - 6, X(30) - X(0) - 2, 12, BAND, rx=6)
    f.rect(X(30) + 2, y - 6, X(126) - X(30) - 2, 12, BAND, rx=6)
    f.arrow([(X(127), y), (X(131), y)], INK2, 1.5)
    gov(X(0), y)
    vote(X(30), y, "twoThirdsPresent")
    f.text(X(30) + 12, y - 12, "67 votes can be enough, for any length", 11.2, INK, 600)
    tag(X(34), y + 14, "elections go on", False)
    # re-declared
    y += 84
    label(y, "State of danger, declared again", "Art. 51(1)-(2)",
          "a new 30 days each time, with no vote at all")
    for d in (0, 30, 60, 90):
        f.rect(X(d) + 2, y - 6, X(30) - X(0) - 4, 12, BAND, rx=6)
        gov(X(d), y)
    gov(X(120), y)
    tag(X(34), y + 14, "elections go on", False)
    # pre-declaration
    y += 84
    label(y, "Before any declaration", "Art. 54",
          "the Government has asked for a declaration")
    f.rect(X(0), y - 6, X(60) - X(0), 12, BAND, rx=6)
    gov(X(0), y)
    f.line(X(60), y - 12, X(60), y + 12, INK, 2)
    f.text(X(60) + 8, y + 4, "decrees lapse on day 60, or when Parliament decides", 11.2, INK)
    tag(X(0) + 12, y + 14, "decrees override statutes without any vote", True)
    # legend
    y += 62
    f.line(28, y - 14, 972, y - 14, GRID)
    vote(40, y + 6, "twoThirdsAll")
    f.text(54, y + 10.5, "vote of two-thirds of all MPs (133)", 11.5, INK2)
    vote(290, y + 6, "twoThirdsPresent")
    f.text(304, y + 10.5, "vote of two-thirds of MPs present (67 or more)", 11.5, INK2)
    gov(606, y + 6)
    f.text(620, y + 10.5, "the Government acts alone", 11.5, INK2)
    # notes
    y += 34
    notes = [
        ("If Parliament cannot meet (Art. 56)",
         "The President declares the state of war or emergency, once the Speaker, the President "
         "of the Constitutional Court and the Prime Minister all find Parliament impeded. Each "
         "of the three can stop it. If the presidency is vacant the Speaker acts as President, "
         "so three people are enough."),
        ("What no special legal order can touch (Art. 52)",
         "The Fundamental Law itself cannot be suspended. Life, dignity, the ban on torture and "
         "the core of criminal procedure keep their full protection. Every other right can be "
         "suspended or restricted beyond the ordinary test."),
    ]
    w = 464
    hmax = max(f.wrap_height(t, w - 28, 11.8) for _, t in notes) + 46
    for i, (h, t) in enumerate(notes):
        x = 28 + i * (w + 16)
        f.rect(x, y, w, hmax, PLANE, rx=8)
        f.text(x + 14, y + 24, h, 12.8, INK, 650)
        f.wrap(x + 14, y + 44, t, w - 28, 11.8, INK2)
    f.close(y + hmax)
    save(f, "special-order")


# ---------------------------------------------------------------------------
# 10. The hierarchy of legal rules
# ---------------------------------------------------------------------------
NORM = {
    "fundamentalLaw": "Fundamental Law",
    "statute": "Statute",
    "govDecree": "Government decree",
    "mnbDecree": "National Bank Governor's decree",
    "pmDecree": "Prime Minister's decree",
    "ministerDecree": "Ministerial decree",
    "regulatorDecree": "Regulator's decree",
    "localDecree": "Local government decree",
}


def fig_hierarchy():
    H = D["hierarchy"]
    below = {tuple(p) for p in H["below"]}
    norms = H["norms"]
    # covering relation (transitive reduction) and layers, both computed from the model
    cover = {(a, b) for (a, b) in below
             if not any((a, c) in below and (c, b) in below for c in norms)}
    depth = {}

    def dep(n):
        if n not in depth:
            ups = [b for (a, b) in below if a == n]
            depth[n] = 0 if not ups else 1 + max(dep(b) for b in ups)
        return depth[n]

    layers = {}
    for n in norms:
        layers.setdefault(dep(n), []).append(n)
    unranked = {frozenset(p) for p in H["unranked"]}
    art = {("statute", "fundamentalLaw"): "T(3)", ("govDecree", "statute"): "15(4)",
           ("mnbDecree", "statute"): "41(5)", ("pmDecree", "govDecree"): "18(3)",
           ("pmDecree", "mnbDecree"): "18(3)", ("ministerDecree", "govDecree"): "18(3)",
           ("ministerDecree", "mnbDecree"): "18(3)", ("regulatorDecree", "pmDecree"): "23(4)",
           ("regulatorDecree", "ministerDecree"): "23(4)", ("localDecree", "regulatorDecree"): "32(3)"}
    assert set(art) == cover, cover
    f = Fig(1000, 0, "The hierarchy of legal rules",
            "An arrow from A to B means the text says A may not conflict with B. The picture is "
            "computed from six separate articles; Lean proves they never rank two kinds of rule in "
            "a circle.",
            "Lean: hierarchy_is_strict_order, top_and_bottom, unranked_pairs, "
            "minister_below_two_unranked, cardinal_has_no_higher_rank, "
            "special_order_unranks_decree_and_statute, fundamental_law_stays_on_top")
    bw, bh, cx, gap = 216, 44, 320, 86
    pos = {}
    y = 128
    for lvl in sorted(layers):
        row = layers[lvl]
        for i, n in enumerate(row):
            x = cx - bw / 2 if len(row) == 1 else (cx - bw - 26 if i == 0 else cx + 26)
            pos[n] = (x, y)
        y += gap
    for (a, b) in sorted(cover):
        ax, ay = pos[a]
        bx, by = pos[b]
        f.curve(ax + bw / 2, ay - 2, bx + bw / 2, by + bh + 4, INK2, 1.5, vertical=True)
    by_row = {}
    for (a, b), s in art.items():
        row = by_row.setdefault(pos[a][1], [])
        if s not in row:
            row.append(s)
    for ry, arts in by_row.items():
        f.text(28, ry - 17, "Art. " + ", ".join(arts), 11.5, INK2, 600)
    for n, (x, y0) in pos.items():
        top = n == "fundamentalLaw"
        f.rect(x, y0, bw, bh, MAJ["twoThirdsAll"] if top else SURFACE, rx=8,
               stroke=None if top else AXIS, sw=1.2)
        f.text(x + bw / 2, y0 + bh / 2 + 4.5, NORM[n], 12.8, "#ffffff" if top else INK, 600, "middle")
    for pair in unranked:
        a, b = sorted(pair, key=lambda n: pos[n][0])
        y0 = pos[a][1] + bh / 2
        f.line(pos[a][0] + bw + 3, y0, pos[b][0] - 3, y0, GAP, 1.8, dash="4 3")
        f.mark_gap(cx, y0, 8)
    # notes
    nx, nw = 612, 360
    ny = 124
    notes = [
        ("ok", "Consistent", "The order is irreflexive, asymmetric and transitive. The "
         "Fundamental Law is above everything and a local decree below everything."),
        ("gap", "Two pairs are left unranked", "Government decree against the National Bank "
         "Governor's decree, and Prime Minister's decree against a ministerial decree. A "
         "minister's decree must yield to both members of the first pair, which may disagree."),
        ("ok", "A cardinal law is not a higher rank", "It is a statute adopted by two-thirds of "
         "those present (Art. T(4)). Nothing in the text puts it above an ordinary statute."),
        ("info", "A special legal order removes one arrow", "In a state of war or emergency, and in "
         "a state of danger once authorised, a Government decree may override statutes "
         "(Art. 53(1)). The Fundamental Law stays on top."),
    ]
    for kind, h, t in notes:
        hh = f.wrap_height(t, nw - 52, 11.8) + 40
        f.rect(nx, ny, nw, hh, {"gap": GAP_BG, "ok": OK_BG, "info": PLANE}[kind], rx=8)
        {"gap": f.mark_gap, "ok": f.mark_ok, "info": f.mark_auto}[kind](nx + 20, ny + 20, 7.5)
        f.text(nx + 36, ny + 24.5, h, 12.8, INK, 650)
        f.wrap(nx + 36, ny + 43, t, nw - 52, 11.8, INK)
        ny += hh + 10
    f.close(max(y - gap + bh + 12, ny))
    save(f, "hierarchy")


# ---------------------------------------------------------------------------
# 11. Coverage of the text
# ---------------------------------------------------------------------------
def roman(n):
    out = ""
    for v, s in ((10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")):
        while n >= v:
            out += s
            n -= v
    return out


def art_name(part, a):
    return [chr(64 + a), roman(a), str(a), str(a)][part]


def fig_coverage():
    cov = D["coverage"]
    parts = ["Foundation, Articles A to U", "Freedom and Responsibility, Articles I to XXXI",
             "The State, Articles 1 to 56", "Closing and miscellaneous provisions, points 1 to 39"]
    col = {"modelled": (MAJ["twoThirdsAll"], "#ffffff"), "abstract": (MAJ["absolute"], "#ffffff"),
           "structureOnly": (NEUTRAL_BG, INK2)}
    lab = {"modelled": "modelled: rules encoded, used in theorems",
           "abstract": "a right, kept as an abstract predicate",
           "structureOnly": "structural checks only"}
    total = {k: sum(c["status"] == k for p in cov for c in p) for k in col}
    n = sum(total.values())
    f = Fig(1000, 0, f"Coverage: all {n} articles of the text",
            "One cell per article. Every article is in the generated index and passes the "
            "structural checks; the coloured ones are also modelled.",
            "Lean: Coverage.coverage, modelled_articles_exist, structure_of_text, all_refs_resolve")
    # legend
    x, y = 28, 108
    for k in ("modelled", "abstract", "structureOnly"):
        f.rect(x, y, 16, 16, col[k][0], rx=3)
        f.text(x + 23, y + 12.5, f"{total[k]}  {lab[k]}", 11.8, INK)
        x += tw(f"{total[k]}  {lab[k]}", 11.8) + 48
    per, cw, ch, g = 28, 31.2, 26, 2.5
    y = 160
    for p, arts in enumerate(cov):
        m = sum(c["status"] == "modelled" for c in arts)
        f.text(28, y, parts[p], 13.2, INK, 650)
        f.text(972, y, f"{m} of {len(arts)} modelled", 11.8, INK2, anchor="end")
        y += 12
        for i, c in enumerate(arts):
            cx = 28 + (i % per) * (cw + g)
            cy = y + (i // per) * (ch + g)
            fill, ink = col[c["status"]]
            f.rect(cx, cy, cw, ch, fill, rx=3)
            name = art_name(p, c["art"])
            f.text(cx + cw / 2, cy + 17, name, 10.5 if len(name) < 5 else 8.6, ink, 600, "middle",
                   spacing="-0.2" if len(name) >= 5 else None)
        y += ((len(arts) - 1) // per + 1) * (ch + g) + 30
    f.close(y - 24)
    save(f, "coverage")


# ---------------------------------------------------------------------------
# 12. Deadlines
# ---------------------------------------------------------------------------
DUTY = {
    "conveneConstituentSitting": ("Convene the new Parliament", "3(1)"),
    "electNewParliament": ("Hold the election after a dissolution", "3(6)"),
    "speakerSignsLaw": ("Sign an adopted law", "6(3)"),
    "presidentSignsLaw": ("Sign and promulgate a law", "6(3)"),
    "courtPreliminaryReview": ("Preliminary review of a law", "6(6)"),
    "electPresident": ("Elect a new President", "11(1)"),
    "finishPresidentialVote": ("Finish the presidential vote", "11(5)"),
    "proposePrimeMinister": ("Propose a Prime Minister", "16(5)"),
    "electPrimeMinister": ("Elect a Prime Minister", "3(3)a"),
    "decideConfidence": ("Decide a confidence motion", "21(5)"),
    "courtJudicialReferral": ("Rule on a judge's referral", "24(2)b"),
    "courtAmendmentReview": ("Review an amendment", "24(6)"),
    "speakerSignsAmendment": ("Sign an amendment", "S(3)"),
    "presidentSignsAmendment": ("Sign and promulgate an amendment", "S(3)"),
    "adoptBudgetByNewYear": ("Adopt the budget", "36(7)"),
    "adoptBudgetByMarch31": ("Adopt the budget, last date", "3(3)b"),
    "endEmergencyAfter30Days": ("State of emergency ends", "50(3)"),
    "endDangerAfter30Days": ("State of danger ends", "51(2)"),
    "endPreDeclarationDecrees": ("Pre-declaration decrees end", "54(3)"),
    "electParliamentAfterWar": ("Hold the election after a state of war", "55(1)"),
}
ACTOR = {"president": "President", "speaker": "Speaker", "constitutionalCourt": "Const. Court",
         "parliament": "Parliament", "government": "Government"}
ANSWER = {"electPrimeMinister": "the President may dissolve Parliament",
          "adoptBudgetByMarch31": "the President may dissolve Parliament",
          "adoptBudgetByNewYear": "the Government spends pro rata",
          "electPresident": "the Speaker acts as President"}
DATE = {"adoptBudgetByNewYear": "by 1 January", "adoptBudgetByMarch31": "by 31 March"}


def fig_deadlines():
    duties = D["duties"]
    groups = [("nothing", "The text says nothing if the deadline is missed"),
              ("textProvidesAnswer", "The text gives an answer"),
              ("lapsesAutomatically", "The effect ends by itself")]
    cnt = {k: sum(d["ifMissed"] == k for d in duties) for k, _ in groups}
    f = Fig(1000, 0, f"{cnt['nothing']} of the {len(duties)} deadlines have no stated consequence",
            "Every deadline the model tracks, with who owes the act, how long they have, and what "
            "the Fundamental Law itself says happens when the time runs out.",
            "Lean: deadlines_without_consequence, self_enforcing, unsanctioned_by_actor, "
            "pocket_veto_cures, constituent_sitting_has_no_fallback")
    X = {"what": 28, "art": 318, "who": 392, "bar": 500, "miss": 722}
    bx = lambda d: X["bar"] + 150 * d / 90
    y = 118
    for k, lab in (("what", "What has to happen"), ("art", "Article"), ("who", "Who owes it"),
                   ("bar", "Time allowed"), ("miss", "If it is missed")):
        f.text(X[k], y, lab, 11.5, INK2, 600)
    y += 10
    f.line(28, y, 972, y, AXIS)
    for key, title in groups:
        rows = [d for d in duties if d["ifMissed"] == key]
        y += 38
        f.text(28, y, title, 14, INK, 650)
        f.text(28 + tw(title, 14, 650) + 12, y, f"{len(rows)} deadlines", 12, INK2)
        y += 10
        for d in rows:
            y += 26
            name, art = DUTY[d["name"]]
            f.text(X["what"], y, name, 12.5, INK, 500)
            f.text(X["art"], y, art, 12, INK2)
            f.text(X["who"], y, ACTOR[d["owedBy"]], 12.2, INK)
            if d["days"]:
                f.rect(X["bar"], y - 9, bx(d["days"]) - X["bar"], 9, "#8a8a8a", rx=2)
                f.text(bx(d["days"]) + 6, y, f'{d["days"]} days', 11.8, INK)
            else:
                f.text(X["bar"], y, DATE[d["name"]], 11.8, INK)
            if key == "nothing":
                f.mark_gap(X["miss"] + 7, y - 4.5, 6.5)
                f.text(X["miss"] + 20, y, "nothing in the text", 12.2, INK, 600)
            elif key == "textProvidesAnswer":
                f.mark_ok(X["miss"] + 7, y - 4.5, 6.5)
                f.text(X["miss"] + 20, y, ANSWER[d["name"]], 12.2, INK)
            else:
                f.mark_auto(X["miss"] + 7, y - 4.5, 6.5)
                f.text(X["miss"] + 20, y, "lapses automatically", 12.2, INK)
            f.line(28, y + 9, 972, y + 9, GRID)
    y += 30
    f.rect(28, y, 944, 50, PLANE, rx=8)
    f.wrap(42, y + 20, "General remedies in the text: removal of the President for an intentional "
           "breach (two-thirds of all MPs, then the Court, Art. 13) or a simple-majority finding of "
           "\"temporary impediment\" (Art. 14(2)). The text names no remedy against the Speaker or "
           "the Constitutional Court.", 916, 11.8, INK2)
    f.close(y + 50)
    save(f, "deadlines")


# ---------------------------------------------------------------------------
# 13. The referendum
# ---------------------------------------------------------------------------
def fig_referendum():
    grid = D["referendum"]
    YES, NO, NONE = "#6a4ce2", "#ee7fac", "#e9e9e6"
    assert grid[40][15] == "Y" and grid[40][0] == "-", "the no-show paradox of the model"
    f = Fig(1000, 0, "The referendum: when is a result binding?",
            "Every split of the electorate into yes, no and stay-at-home, coloured by the outcome "
            "the model computes (Art. 8(4)). Opponents can defeat a question by not voting.",
            "Lean: Referendum.result, binding_needs_quarter, quarter_is_tight, no_show_paradox, "
            "boycott_always_works, voting_no_helps_only_a_majority, only_electors_can_force, "
            "rules_of_the_game_excluded")
    px0, base, s = 92, 560, 4.2
    X = lambda v: px0 + v * s
    Y = lambda v: base - v * s
    col = {"Y": YES, "N": NO, "-": NONE}
    for yes, row in enumerate(grid):
        n = 0
        while n < len(row):
            m = n
            while m + 1 < len(row) and row[m + 1] == row[n]:
                m += 1
            f.rect(X(yes), Y(m + 1), s + 0.4, (m - n + 1) * s + 0.4, col[row[n]])
            n = m + 1
    # axes
    f.line(X(0), Y(0), X(101), Y(0), AXIS)
    f.line(X(0), Y(0), X(0), Y(101), AXIS)
    for v in (0, 25, 50, 75, 100):
        f.line(X(v), Y(0), X(v), Y(0) + 5, AXIS)
        f.text(X(v), Y(0) + 19, f"{v}%", 11.2, INK2, anchor="middle")
        f.line(X(0) - 5, Y(v), X(0), Y(v), AXIS)
        f.text(X(0) - 9, Y(v) + 4, f"{v}%", 11.2, INK2, anchor="end")
    f.text(X(50), Y(0) + 40, "voted yes, share of all electors", 12, INK2, anchor="middle")
    f.raw(f'<text x="{X(0) - 52:.1f}" y="{Y(50):.1f}" font-size="12" fill="{INK2}" text-anchor="middle" '
          f'transform="rotate(-90 {X(0) - 52:.1f} {Y(50):.1f})">voted no, share of all electors</text>')
    # region labels
    f.text(X(60), Y(14), "binding YES", 14, "#ffffff", 700, "middle")
    f.text(X(17), Y(58), "binding NO", 14, "#0b0b0b", 700, "middle")
    f.text(X(14), Y(13), "not binding", 13, INK, 600, "middle")
    f.text(X(14), Y(13) + 16, "turnout too low", 11.2, INK2, anchor="middle")
    f.text(X(66), Y(58), "impossible:", 11.2, INK2, anchor="middle")
    f.text(X(66), Y(58) + 15, "more than 100%", 11.2, INK2, anchor="middle")
    # the paradox
    f.arrow([(X(40.5), Y(14)), (X(40.5), Y(2.2))], INK, 1.8)
    f.circle(X(40.5), Y(15.5), 6, SURFACE, INK, 2.5)
    f.circle(X(40.5), Y(0.5), 6, SURFACE, INK, 2.5)
    f.text(X(40.5) + 12, Y(15.5) - 8, "A", 13, "#ffffff", 700)
    f.text(X(40.5) - 20, Y(0.5) - 6, "B", 13, INK, 700)
    # legend
    lx = 92
    for c, lab in ((YES, "valid, more yes than no"), (NO, "valid, more no than yes"),
                   (NONE, "not valid, or a tie")):
        f.rect(lx, 118, 16, 16, c, rx=3)
        f.text(lx + 23, 130.5, lab, 11.8, INK)
        lx += tw(lab, 11.8) + 52
    # cards
    nx, nw, ny = 566, 406, 150
    cards = [
        ("Valid only above half", "A referendum is valid if more than half of all electors cast a "
         "valid vote, and decided by the larger side."),
        ("A binding result needs over a quarter", "The winning side is always more than 25% of "
         "all electors. A quarter plus one vote can be enough if the other side nearly matches it."),
        ("The no-show paradox: A and B", "A: 40% vote yes and 15% vote no, so the question is "
         "carried. B: the same 15% stay home instead, and it fails. Whenever supporters are at "
         "most half the electorate, a boycott by all opponents defeats the question."),
        ("Who can start one", "200,000 electors: Parliament must order it. 100,000 electors, the "
         "President or the Government: Parliament may. MPs have no initiative."),
        ("Never about", "amending the Fundamental Law, the budget and taxes, the election laws, "
         "treaty obligations, appointments, dissolving Parliament or a local council, war and the "
         "special legal order, military operations, amnesty."),
    ]
    for h, tx in cards:
        hh = f.wrap_height(tx, nw - 28, 11.8) + 40
        f.rect(nx, ny, nw, hh, PLANE, rx=8)
        f.text(nx + 14, ny + 23, h, 12.8, INK, 650)
        f.wrap(nx + 14, ny + 42, tx, nw - 28, 11.8, INK2)
        ny += hh + 8
    f.close(max(Y(0) + 50, ny - 8))
    save(f, "referendum")


# ---------------------------------------------------------------------------
# 14. Rights: what is protected and what outranks what
# ---------------------------------------------------------------------------
RIGHT = {
    "life": ("Life", "II"), "dignity": ("Human dignity", "II"),
    "noTorture": ("Ban on torture", "III"),
    "criminalProcessCore": ("Core of criminal process", "XXVIII(2)-(6)"),
    "fairHearing": ("Fair hearing", "XXVIII(1)"),
    "childProtection": ("The child's right to protection and care", "XVI(1)"),
    "privacyAndHome": ("Private life and home", "VI(1)"),
    "communityDignity": ("Dignity of communities", "IX(5)"),
    "localIdentity": ("Local identity", "XXVII(1)"),
    "nonRefoulement": ("Non-refoulement", "XIV(3)"), "liberty": ("Liberty", "IV"),
    "assembly": ("Assembly", "VIII(1)"), "expression": ("Expression", "IX(1)"),
    "residence": ("Choice of residence", "XXVII(1)"), "property": ("Property", "XIII"),
    "vote": ("The vote", "XXIII"), "other": ("all other rights", ""),
}


def fig_rights():
    R = D["rights"]
    sus = {r["name"]: r["suspendable"] for r in R["rights"]}
    prec = {tuple(p) for p in R["precedes"]}
    locked = [r["name"] for r in R["rights"] if not r["suspendable"]]
    assert locked == ["life", "dignity", "noTorture", "criminalProcessCore"]
    child_over = {b for (a, b) in prec if a == "childProtection"}
    assert child_over == set(sus) - {"life", "childProtection"}
    specific = sorted(p for p in prec if p[0] != "childProtection")
    f = Fig(1000, 0, "Rights: two scales that do not line up",
            "The text states a few priorities between rights (arrows: the upper right prevails) and, "
            "separately, lists the rights no special legal order may suspend (dark frame). Rights "
            "stay uninterpreted in the model.",
            "Lean: non_suspendable_rights, dignity_never_suspended, priorities_acyclic, "
            "child_protection_is_top, child_protection_outranks_dignity, "
            "top_ranked_right_is_suspendable, life_and_child_protection_unranked, interpretation_decides")
    bw, bh = 150, 50
    pos = {}

    def node(name, x, y, w=bw):
        pos[name] = (x, y, w)
        title, art = RIGHT[name]
        f.rect(x, y, w, bh, SURFACE, rx=8, stroke=AXIS, sw=1.2)
        f.text(x + w / 2, y + 21, title, 12.5, INK, 600, "middle")
        f.text(x + w / 2, y + 38, f"Art. {art}", 11, INK2, anchor="middle")

    # top
    tx, tw_, ty = 330, 340, 124
    f.rect(tx, ty, tw_, 62, WARN_BG, rx=8, stroke="#e0b64a", sw=1.2)
    f.text(tx + tw_ / 2, ty + 24, RIGHT["childProtection"][0], 13, INK, 650, "middle")
    f.text(tx + tw_ / 2, ty + 42, "Art. XVI(1): precedes every other right except life",
           11.2, INK, anchor="middle")
    f.text(tx + tw_ / 2, ty + 56, "but can itself be suspended", 11.2, WARN, 650, "middle")
    # frame of non-suspendable rights
    fy = 260
    f.rect(20, fy - 34, 4 * (bw + 8) + 12, bh + 50, "none", rx=10, stroke=INK, sw=1.8)
    f.text(32, fy - 14, "CANNOT BE SUSPENDED, EVEN IN A STATE OF WAR (ART. 52(2))", 10.5, INK, 700,
           spacing="0.5")
    x = 30
    for nme in locked:
        node(nme, x, fy)
        x += bw + 8
    node("privacyAndHome", 680, fy, 140)
    node("communityDignity", 828, fy, 150)
    # bottom row
    by = 420
    node("expression", 560, by)
    node("assembly", 718, by, 110)
    node("localIdentity", 30, by)
    node("residence", 30, by + 104)
    # priorities stated one by one
    for a, b in specific:
        ax, ay, aw = pos[a]
        bx, b_y, b_w = pos[b]
        f.curve(ax + aw / 2, ay + bh + 2, bx + b_w / 2, b_y - 4, INK2, 1.5, vertical=True)
    # the child's blanket priority
    f.path(f"M{tx + tw_ / 2},{ty + 62} V{fy - 50} M196,{fy - 50} H978 M196,{fy - 50} v10 "
           f"M978,{fy - 50} v10", INK2, 1.5)
    f.text(590, fy - 56, "prevails over all of these, and over every right below", 11.2, INK2)
    f.text(30, fy - 56, "Life: unranked", 11.2, INK2)
    # others
    oy = by + 6
    f.text(230, oy + 10, "No priority stated, and suspendable:", 11.8, INK2)
    ox = 230
    oy += 20
    for nme in ("fairHearing", "nonRefoulement", "liberty", "property", "vote", "other"):
        w = f.chip(ox, oy, RIGHT[nme][0], NEUTRAL_BG, INK, 11.5, weight=500)
        ox += w + 6
        if ox > 470:
            ox, oy = 230, oy + 26
    # findings
    ny = by + 104
    f.rect(230, ny, 742, 50, WARN_BG, rx=8)
    f.wrap(244, ny + 20, "Read literally, the child's right outranks human dignity, yet it can be "
           "suspended in a special legal order while the ban on torture, which it outranks, cannot. "
           "The stated priorities never form a circle.", 714, 11.8, INK)
    f.close(ny + 54)
    save(f, "rights")


# ---------------------------------------------------------------------------
# 15. Cross-references
# ---------------------------------------------------------------------------
def fig_crossrefs():
    cov = D["coverage"]
    refs = D["census"]["refs"]
    sizes = [len(p) for p in cov]
    step, gapw = 5.9, 26
    start, x = [], 34
    for n in sizes:
        start.append(x)
        x += n * step + gapw
    P = lambda part, a: start[part] + (a - 0.5) * step
    pairs = {}
    for s, t in refs:
        a, b = (s[0], s[1]), (t[0], t[1])
        if a != b:
            pairs[(a, b)] = pairs.get((a, b), 0) + 1
    indeg = {}
    for (a, b), n in pairs.items():
        indeg[b] = indeg.get(b, 0) + n
    internal = len(refs) - sum(pairs.values())
    f = Fig(1000, 0, f"The text refers to itself {len(refs)} times, and every reference resolves",
            f"Each arc links an article to an article it cites ({sum(pairs.values())} between "
            f"articles, {internal} inside one article). Bars below show how often an article is cited.",
            "Lean: all_refs_resolve, refs_count, refs_to_repealed, "
            "closing_points_beyond_declared_range, closing_23_names_abolished_regimes")
    base = 372
    for (a, b), n in sorted(pairs.items()):
        x1, x2 = P(*a), P(*b)
        rx = abs(x2 - x1) / 2
        ry = min(238, 16 + rx * 0.6)
        sweep = 1 if x1 < x2 else 0
        f.path(f"M{x1:.1f},{base} A{rx:.1f},{ry:.1f} 0 0 {sweep} {x2:.1f},{base}", "#3b3b3b",
               1 + 0.5 * (n - 1), opacity=0.3)
    names = ["Foundation (A to U)", "Freedom and Responsibility (I to XXXI)", "The State (1 to 56)",
             "Closing provisions (1 to 39)"]
    for p, n in enumerate(sizes):
        f.line(start[p], base, start[p] + n * step, base, INK, 1.5)
        f.text(start[p] + n * step / 2, base + 86, names[p], 11.8, INK, 600, "middle")
        for a in range(1, n + 1):
            d = indeg.get((p, a), 0)
            if d:
                f.rect(P(p, a) - 1.8, base + 3, 3.6, d * 3.2, "#4a4a4a", rx=1)
    top = sorted(indeg.items(), key=lambda kv: -kv[1])[:6]
    last_x, last_y = -99, 0
    for (p, a), d in sorted(top, key=lambda kv: P(*kv[0])):
        ly = base + 3 + d * 3.2 + 12
        if P(p, a) - last_x < 18 and abs(ly - last_y) < 12:
            ly = last_y + 12
        f.text(P(p, a), ly, art_name(p, a), 10.5, INK, 650, "middle")
        last_x, last_y = P(p, a), ly
    ty = base + 116
    f.text(28, ty, "Most cited:", 12, INK, 650)
    lx = 110
    for (p, a), d in top:
        name = ("closing point " if p == 3 else "Art. ") + art_name(p, a)
        lx += f.chip(lx, ty - 14.5, f"{name}: {d} times", NEUTRAL_BG, INK, 11.5, weight=500) + 6
    f.close(ty + 12)
    save(f, "crossrefs")


# ---------------------------------------------------------------------------
# 16. Where the theorems are, and how the pieces fit
# ---------------------------------------------------------------------------
MODULE = [
    ("TextAudit", "the text's structure, cross-references and thresholds against the model"),
    ("Coverage", "which of the 147 articles are modelled"),
    ("Basic", "votes, quorum, majorities, decisions"),
    ("Thresholds", "what each bloc size can pass or block"),
    ("Parliament", "continuity, term limits, losing a mandate"),
    ("Legislation", "the President's interventions on a law"),
    ("Amendment", "amending the Fundamental Law"),
    ("Referendum", "initiative, subjects, validity"),
    ("President", "election, removal, succession"),
    ("Powers", "the President's powers and the countersignature"),
    ("Government", "formation, no-confidence, dissolution"),
    ("Offices", "19 offices: selection, term, stand-in"),
    ("PowerMap", "what a bare majority can staff"),
    ("Court", "the Constitutional Court"),
    ("Budget", "the debt rule and the budget deadline"),
    ("SpecialOrder", "war, emergency, danger"),
    ("Hierarchy", "the ranking of legal rules"),
    ("LocalGov", "local councils"),
    ("Citizenship", "suspension of citizenship"),
    ("Rights", "suspension and stated priorities"),
    ("Duties", "deadlines and their consequences"),
    ("Deontic", "a generic collision checker for rules"),
    ("Collisions", "50 rules from the text, every pair checked"),
    ("Overlaps", "shared functions, closed lists, cheaper routes"),
    ("Paradoxes", "self-reference and duties that cannot be met"),
    ("Goedel", "Gödel's loophole as three safeguards; a regress; the diagonal"),
    ("Consistency", "one lawful scenario through all the rules"),
]


def fig_proofmap():
    per = {}
    for name, locs in THEOREMS.items():
        for rel, _ in locs:
            m = os.path.splitext(os.path.basename(rel))[0]
            per[m] = per.get(m, 0) + 1
    assert set(per) <= {m for m, _ in MODULE}, set(per) - {m for m, _ in MODULE}
    f = Fig(1000, 0, f"Where the {N_THEOREMS} theorems are",
            "Theorems per Lean file. Every one is checked by the Lean kernel on each build, with no "
            "sorry and no axioms beyond Lean's standard three.",
            "Counted from the sources by scripts/figures.py. Axiom audit: FundamentalLaw/Consistency.lean")
    mx = max(per.values())
    y = 112
    for m, desc in MODULE:
        n = per.get(m, 0)
        y += 24
        f.text(28, y, m + ".lean", 12.2, INK, 600)
        f.rect(170, y - 10, 300 * n / mx, 11, "#4a4a4a", rx=2.5)
        f.text(170 + 300 * n / mx + 7, y, str(n), 12, INK, 650)
        f.text(520, y, desc, 12, INK2)
        f.line(28, y + 8, 972, y + 8, GRID)
    f.close(y + 14)
    save(f, "proofmap")


def fig_pipeline():
    c = D["census"]
    f = Fig(1000, 0, "From the official text to a checked figure",
            "Nothing in the chain is retyped by hand: the index of the text and the tables behind "
            "the figures are both generated, and Lean checks that the model agrees with the index.",
            "scripts/extract.py, FundamentalLaw/TextAudit.lean, scripts/Export.lean, scripts/figures.py")
    w, h, g = 216, 108, 26
    row1 = [
        ("Official text", ["njt.hu, in force from 1 October 2026", "source/alaptorveny_2026-10-01.txt"],
         None),
        ("extract.py", ["parses articles, paragraphs, points, references and voting phrases"], None),
        ("Generated/Census.lean", [f'{c["provisions"]} provisions, {len(c["refs"])} cross-references, '
                                   f'{len(c["thresholdPhrases"])} threshold phrases'], None),
        ("TextAudit.lean", ["proves the index and the model agree, in both directions"],
         MAJ["twoThirdsAll"]),
    ]
    row2 = [
        ("The model", [f"{len(MODULE) - 3} files of definitions, each citing its article"], None),
        (f"{N_THEOREMS} theorems", ["checked by the Lean kernel on every build"], MAJ["twoThirdsAll"]),
        ("Export.lean", ["evaluates the same definitions and writes docs/data/model.json"], None),
        ("figures.py", ["draws every figure on this page from that file"], None),
    ]
    y1, y2 = 118, 118 + h + 54
    for y, row in ((y1, row1), (y2, row2)):
        for i, (t, lines, acc) in enumerate(row):
            x = 28 + i * (w + g)
            f.box(x, y, w, h, t, lines, accent=acc)
            if i < 3:
                f.arrow([(x + w + 3, y + h / 2), (x + w + g - 4, y + h / 2)], INK2)
    # the audit ties the two rows together
    xa = 28 + 3 * (w + g) + w / 2
    f.arrow([(xa, y1 + h + 3), (xa, y1 + h + 24), (28 + w / 2, y1 + h + 24), (28 + w / 2, y2 - 4)],
            MAJ["twoThirdsAll"], 1.8)
    f.text(500, y1 + h + 42, "the model's thresholds must match the text's wording, or the build fails",
           11.5, INK2, anchor="middle")
    f.close(y2 + h + 4)
    save(f, "pipeline")

# ---------------------------------------------------------------------------
# Collisions between provisions
# ---------------------------------------------------------------------------
NOTES = json.load(open(os.path.join(ROOT, "docs", "data", "collision_notes.json"), encoding="utf-8"))
KIND = {"contradiction": "duty against ban", "powerVsBan": "power against ban",
        "dutyVsDiscretion": "duty against discretion"}


def short_src(src):
    src = re.sub(r",? \d(st|nd|rd)(–\d(st|nd|rd))? sentence", "", src)
    return src.replace("closing point", "closing")


def fig_collisions():
    C = D["collisions"]
    rule = {r["name"]: r for r in C["rules"]}
    found = C["found"]
    by = {k: [f for f in found if f["settled"] == k] for k in ("open_", "bySpecialty", "byTheText")}
    assert sum(len(v) for v in by.values()) == len(found)
    assert "all_collisions" in THEOREMS and "open_collisions" in THEOREMS and "census" in THEOREMS
    f = Fig(1000, 0, f"{len(found)} collisions between provisions, and what settles them",
            f"{len(rule)} rules read from the text, every pair checked in Lean. Two rules collide when "
            "they address the same actor and act, can apply in the same situation, and pull apart.",
            "Lean: all_collisions, census, open_collisions, every_collision_has_a_situation, "
            "order_does_not_matter (FundamentalLaw/Collisions.lean). The choice and encoding of the "
            "rules is a reading of the text.")
    # tiles
    tiles = [
        (f'{C["pairsChecked"]:,}', "pairs of rules checked", None),
        (str(len(found)), "pairs collide", None),
        (str(len(by["byTheText"])), "settled by the text", "ok"),
        (str(len(by["bySpecialty"])), "settled only by reading the narrower rule as an exception", "warn"),
        (str(len(by["open_"])), "left open", "gap"),
    ]
    x, y, w = 28, 112, 181
    for big, label, st in tiles:
        f.rect(x, y, w, 84, PLANE, rx=8)
        f.text(x + 14, y + 38, big, 30, INK, 650)
        tx = x + 14
        if st == "ok":
            f.mark_ok(x + 21, y + 56, 6.5); tx = x + 34
        elif st == "gap":
            f.mark_gap(x + 21, y + 56, 6.5); tx = x + 34
        elif st == "warn":
            f.circle(x + 21, y + 56, 6.5, WARN); tx = x + 34
        f.wrap(tx, y + 60, label, w - (tx - x) - 10, 11.5, INK, 600, 1.3)
        x += w + 9.75
    y += 84 + 34

    def section(title, sub, y):
        f.text(28, y, title, 14.5, INK, 650)
        f.wrap(28, y + 18, sub, 944, 12, INK2)
        return y + 18 + f.wrap_height(sub, 944, 12) + 4

    def rows(items, y, mark):
        for it in items:
            a, b = rule[it["first"]], rule[it["second"]]
            note = NOTES["notes"][it["first"] + "|" + it["second"]]
            la, lb = NOTES["rules"][a["name"]], NOTES["rules"][b["name"]]
            ha = f.wrap_height(la, 300, 12, 600, 1.3)
            hb = f.wrap_height(lb, 300, 12, 600, 1.3)
            hn = f.wrap_height(note, 478, 12, 400, 1.38) + 16
            h = max(ha + hb + 12, hn) + 14
            f.line(28, y, 972, y, GRID)
            cy = y + 22
            if mark == "gap":
                f.mark_gap(38, cy - 4, 6.5)
            else:
                f.circle(38, cy - 4, 6.5, WARN)
            f.text(56, cy, short_src(a["src"]), 11.5, INK2, 600)
            f.wrap(160, cy, la, 300, 12, INK, 600, 1.3)
            cy2 = cy + ha + 6
            f.text(56, cy2, short_src(b["src"]), 11.5, INK2, 600)
            f.wrap(160, cy2, lb, 300, 12, INK, 600, 1.3)
            kind = "two duties that exclude each other" if a["mode"] == b["mode"] == "must" else KIND[it["kind"]]
            f.text(494, y + 22, kind.upper(), 10, INK2, 650, spacing="0.5")
            f.wrap(494, y + 39, note, 478, 12, INK, 400, 1.38)
            y += h
        f.line(28, y, 972, y, GRID)
        return y

    y = section("Left open by the text",
                "Neither rule refers to the other and neither is the narrower one.", y)
    y = rows(by["open_"], y + 6, "gap") + 34
    y = section("Settled only by specialty",
                "No cross-reference, but one rule covers a narrower situation. The Fundamental Law never "
                "states that the narrower rule prevails; that is the reader's maxim.", y)
    y = rows(by["bySpecialty"], y + 6, "warn") + 34
    y = section("Settled by the text",
                "One provision refers to the other, or states the rule for the overlap in so many words.", y)
    y += 8
    col_w = 236
    for i, it in enumerate(by["byTheText"]):
        cx = 28 + (i % 4) * col_w
        cyy = y + 14 + (i // 4) * 24
        f.mark_ok(cx + 7, cyy - 4, 5.5)
        f.text(cx + 20, cyy, short_src(rule[it["first"]]["src"]) + "  and  " +
               short_src(rule[it["second"]]["src"]), 12, INK)
    y += 14 + ((len(by["byTheText"]) + 3) // 4) * 24
    f.close(y)
    save(f, "collisions")


def fig_issues():
    O = D["overlaps"]
    pros = [fn for fn in O["functions"] if fn["line"] == "ordinaryAct"]
    assert len(pros) == 3 and all([h["organ"] for h in fn["holders"]] == ["prosecution", "assetOffice"]
                                  for fn in pros)
    assert O["twoThirdsUnderOrdinaryActs"] == ["ombudsman", "ombudsmanDeputy", "auditOfficePresident"]
    n_raise = len(O["raisableThresholds"])
    n_card = len(D["census"]["cardinalMentions"])
    stay = {r["stateLasts"]: r["day"] for r in O["latestFirstSitting"]}
    assert O["latestFirstSittingNormal"] == 30 and stay[365] == 395
    cards = [
        ("Invalid, and the legal basis", "Avowal · closing 2, 26, 19, 20, 25",
         "The Avowal declares the 1949 Constitution invalid. Closing point 2 adopts the Fundamental Law "
         "on its basis, point 26 repeals it, and three more points keep applying parts of it. No "
         "reading makes the Avowal and point 2 literally true together.", "no_literal_reading"),
        ("A third mandate ends when it is won", "XXIII(2) · 4(3)e · closing 39",
         "A mandate ends when \"the conditions of election\" cease. If the three-election limit is such "
         "a condition, winning a third election ends the mandate, and 67 MPs can declare it. Closing "
         "point 39 shields only the mandates held on 1 October 2026.", "third_mandate_ends_when_won"),
        ("An outgoing Parliament can stay", "3(1) · 49(2) · 53(4) · 55(1)",
         "A state of war or emergency declared after an election, before the new Parliament sits, "
         f"postpones the first sitting until 30 days after it ends: day {stay[365]} if it lasts a "
         "year, against day 30 normally. The outgoing Parliament can declare it with 133 votes and is "
         "the body that ends it.", "outgoing_parliament_can_stay"),
        ("A caretaker outlasts the eight-year limit", "16(3) · 20(2)h · 22(2)",
         "The limit counts time with a mandate. A Prime Minister who resigns stays on as caretaker "
         "until a successor is elected, and the text sets no time limit for that.",
         "caretaker_outlasts_the_limit"),
        ("Two public prosecutors", "29 · 42",
         "The prosecution service and the Asset Recovery and Protection Office are each \"the public "
         "prosecutor\", with the same rights over investigations and in court. Where one ends and the "
         "other begins is left to an ordinary Act.", "prosecution_is_duplicated"),
        ("A third can bring the Government down", "21(2) · 21(4)",
         "If the Prime Minister ties confidence to a two-thirds bill, 67 of 199 defeat the bill and "
         "the Government with it. A motion of no confidence needs 100.",
         "third_topples_government_on_tied_vote"),
        ("The debt brake's yardstick", "36(4)–(5) · 37(6)",
         "How debt and GDP are counted is set by an ordinary Act, passed by the same majority the "
         "brake is meant to bind. For any level of debt, some method of counting complies.",
         "some_method_always_complies"),
        ("In war, only the Fundamental Law binds a decree", "52(1) · 52(5) · 53(1)",
         "A decree may suspend \"some Acts\". None is exempt, including the Act that defines the "
         "Government's extraordinary measures.", "war_decree_bound_only_by_the_fundamental_law"),
        ("A ban with no guaranteed way to obey it", "XXII(1)–(3)",
         "Living in public spaces is forbidden. The State must only \"strive\" to offer housing and "
         "shelter, so it can meet its duty while a person has no lawful place to be.",
         "ban_without_guaranteed_alternative"),
        ("A prohibition with no forum", "C(2) · S(2) · 24(5)",
         "Nobody may aim at the exclusive possession of power. An amendment that hands it to one actor "
         "is reachable under Art. S, and the Court may check procedure only.", "c2_has_no_forum"),
        ("Elected by two-thirds, regulated by a majority", "30(5) · 43(4)",
         "The Commissioner for Fundamental Rights and the President of the State Audit Office need "
         "133 votes to elect. Their detailed rules are left to an ordinary Act: 51 votes.",
         "two_thirds_offices_under_ordinary_acts"),
        ("Duties of Parliament that no MP owes", "4(1) · 8(1) · 36(1)",
         "MPs cannot be instructed, so every duty of Parliament can fail lawfully. Where it needs "
         f"two-thirds, a willing majority cannot discharge it, and {n_card} paragraphs reserve matters "
         "to cardinal Acts.", "every_duty_can_fail_lawfully"),
        ("Standing orders can raise the bar", "5(6)–(7)",
         f"Two-thirds of those present, as few as 67, can require a qualified majority for any of {n_raise} "
         "kinds of decision that have none, ordinary Acts included.", "standing_orders_can_entrench"),
        ("A dissolved Parliament in wartime", "3(1) · 55(2)",
         "A dissolved Parliament keeps its mandate, yet the President \"may\" convene it in wartime. "
         "Either that sentence adds nothing, or whether Parliament meets is the President's choice.",
         "dissolved_parliament_dilemma"),
    ]
    for c in cards:
        assert c[3] in THEOREMS, c[3]
    f = Fig(1000, 0, "Fourteen issues the pair check cannot see",
            "Self-reference, rules that defeat themselves, one function given to two organs, and results "
            "that a lower threshold can reach. Each card names the articles and the theorem.",
            "Lean: FundamentalLaw/Paradoxes.lean, FundamentalLaw/Overlaps.lean. Each statement holds for "
            "the text as modelled; several depend on a reading, which the theorem states.")
    cw, gap = 466, 12
    y = 116
    for i in range(0, len(cards), 2):
        pair = cards[i:i + 2]
        hs = [f.wrap_height(c[0], cw - 32, 13.5, 600, 1.3) + f.wrap_height(c[2], cw - 32, 12, 400, 1.4)
              for c in pair]
        h = max(hs) + 74
        for j, (title, arts, body, thm) in enumerate(pair):
            x = 28 + j * (cw + gap)
            f.rect(x, y, cw, h, SURFACE, rx=8, stroke=AXIS, sw=1.2)
            f.text(x + 16, y + 22, arts, 11, INK2, 650)
            ty = f.wrap(x + 16, y + 44, title, cw - 32, 13.5, INK, 600, 1.3)
            ty = f.wrap(x + 16, ty + 4, body, cw - 32, 12, INK, 400, 1.4)
            f.text(x + 16, y + h - 14, thm, 11, INK2)
        y += h + gap
    f.close(y - gap + 4)
    save(f, "issues")


def fig_goedel():
    G = D["goedel"]
    names = {(False, False, False): "No safeguard",
             (True, False, False): "A limit that nobody may apply",
             (False, True, False): "A forum with nothing to apply",
             (False, False, True): "A lock on nothing",
             (True, True, False): "A limit and a forum, both repealable",
             (True, False, True): "A locked limit that nobody may apply",
             (False, True, True): "A locked forum with nothing to apply",
             (True, True, True): "A limit, a forum and a lock"}
    order = list(names)
    des = {(d["limit"], d["forum"], d["lock"]): d for d in G["designs"]}
    assert set(des) == set(names)
    assert [des[k]["steps"] for k in order] == [1, 1, 1, 1, 2, 1, 1, None]
    hu = {(h["limit"], h["forum"], h["lock"]): h for h in G["hungary"]}
    assert set(hu) == {(False, False, False), (True, False, False)}
    assert all(h["steps"] == 1 for h in hu.values())
    hu_label = {"conductOnly": "the Fundamental Law, if Art. C(2) concerns conduct only",
                "bindsAmendments": "the Fundamental Law, if Art. C(2) binds amendments"}
    f = Fig(1000, 0, "Gödel's loophole as a question of three safeguards",
            "Can a sequence of amendments, each adopted by the required majority, enact what the "
            "constitution is meant to rule out? Only a limit, a forum and a lock together prevent it.",
            "Lean: FundamentalLaw/Goedel.lean (capture_reachable_iff, designs, hungary_one_step, "
            "hungary_lawful_iff). Limit: a clause forbids the content. Forum: a body may refuse effect "
            "to an amendment for its content. Lock: neither may be repealed.")
    xs = {"limit": 400, "forum": 470, "lock": 540}
    y = 128
    for key, x in xs.items():
        f.text(x, y, key.upper(), 10, INK2, 650, "middle", spacing="0.5")
    f.text(600, y, "AMENDMENTS NEEDED", 10, INK2, 650, spacing="0.5")
    f.text(770, y, "IS THE ROUTE LAWFUL?", 10, INK2, 650, spacing="0.5")
    y += 12
    dark = "#4a4a4a"
    for k in order:
        d = des[k]
        h = 58 if k in hu else 40
        if d["steps"] == 1 and not d["oneStepLawful"] and d["lawfulRoute"]:
            h = max(h, 52)
        f.line(28, y, 972, y, GRID)
        if k in hu:
            f.rect(28, y + 1, 944, h - 2, SURFACE)
        cy = y + 24
        f.text(40, cy, names[k], 12.5, INK, 600)
        if k in hu:
            f.text(40, cy + 19, "This is " + hu_label[hu[k]["reading"]], 11.5, INK2)
        for (key, x), on in zip(xs.items(), k):
            if on:
                f.circle(x, cy - 4, 6, dark)
            else:
                f.circle(x, cy - 4, 5.5, "#ffffff", AXIS, 1.5)
        if d["steps"] is None:
            f.mark_ok(607, cy - 4, 6.5)
            f.text(622, cy, "no number is enough", 12, INK, 600)
            f.text(770, cy, "there is no route", 12, INK2)
        else:
            for i in range(d["steps"]):
                f.rect(600 + i * 19, cy - 11, 14, 14, dark, rx=2.5)
            f.text(600 + d["steps"] * 19 + 6, cy, "one" if d["steps"] == 1 else "two", 12, INK, 600)
            if d["steps"] == 2 or d["oneStepLawful"]:
                assert d["lawfulRoute"]
                f.text(770, cy, "yes", 12, INK2)
            elif d["lawfulRoute"]:
                f.wrap(770, cy - (8 if k in hu else 7), "only in two amendments; the one is unlawful "
                       "and still takes effect", 200, 11.5, INK2, 400, 1.3)
            else:
                f.text(770, cy, "no, but it takes effect", 12, INK2)
        y += h
    f.line(28, y, 972, y, GRID)
    y += 30
    notes = [
        ("One amendment, 133 of 199 votes.",
         "The text has no forum: Art. 24(5) confines the Constitutional Court to procedure. It has "
         "no lock: Art. S, C(2) and 24(5) can be amended like any other provision."),
        ("Lawful, or unlawful with nobody to say so.",
         "If Art. C(2) does not bind amendments, the step is lawful. If it does, the step is "
         "unlawful and still takes effect, and two lawful amendments do the same: repeal C(2), "
         "then enact what it forbade."),
        ("No single addition closes it.",
         "Review of content without a lock buys one amendment: the first repeals the review. The "
         "Court itself is elected by the majority that amends."),
    ]
    cw = 300
    hs = [f.wrap_height(t, cw, 12.5, 600, 1.3) + f.wrap_height(b, cw, 12, 400, 1.4) for t, b in notes]
    for i, (t, b) in enumerate(notes):
        x = 28 + i * (cw + 22)
        ty = f.wrap(x, y, t, cw, 12.5, INK, 600, 1.3)
        f.wrap(x, ty + 3, b, cw, 12, INK, 400, 1.4)
    f.close(y + max(hs))
    save(f, "goedel")


def fig_evidence():
    from findings import BASIS
    findings = json.load(open(os.path.join(ROOT, "docs", "data", "findings.json"), encoding="utf-8"))
    audit = json.load(open(os.path.join(ROOT, "docs", "data", "audit.json"), encoding="utf-8"))
    assert len(audit) == N_THEOREMS, "run scripts/audit.py --json"
    count = {k: sum(x["basis"] == k for x in findings) for k, _, _ in BASIS}
    assert sum(count.values()) == len(findings)
    f = Fig(1000, 0, f"What the {len(findings)} findings rest on",
            "A proof shows that a statement follows from the model. It does not show that the model "
            "reads the text correctly. Each finding is graded by which of the two carries the weight.",
            "Grades: docs/data/findings.json, assigned by hand. Theorem kinds: scripts/audit.py, "
            "counted from the Lean sources.")
    mx = max(count.values())
    y = 122
    for k, label, meaning in BASIS:
        n = count[k]
        h = max(f.wrap_height(meaning, 452, 12, 400, 1.38), 30) + 22
        f.line(28, y, 972, y, GRID)
        f.text(28, y + 26, label[0].upper() + label[1:], 12.5, INK, 600)
        f.rect(310, y + 15, max(150 * n / mx, 3), 13, "#4a4a4a", rx=2.5)
        f.text(310 + 150 * n / mx + 8, y + 26, str(n), 12.5, INK, 650)
        f.wrap(520, y + 24, meaning, 452, 12, INK2, 400, 1.38)
        y += h
    f.line(28, y, 972, y, GRID)
    y += 34
    kinds = {k: sum(t["kind"] == k for t in audit) for k in ("computed", "general", "induction")}
    f.text(28, y, f"The {N_THEOREMS} theorems, by what Lean had to do", 13.5, INK, 600)
    y += 14
    tiles = [
        (kinds["computed"], "checked by computing",
         "A statement with no variables: Lean evaluates the definitions and compares. It certifies "
         "what a table or a fixed example says."),
        (kinds["general"], "general statements",
         "About every house size, every vote, every reading or every content, proved by case "
         "analysis and arithmetic."),
        (kinds["induction"], "proved by induction",
         "About every sequence of steps of any length: careers, interventions, declarations, "
         "amendments."),
    ]
    tw_, th_ = 304, 0
    th_ = max(f.wrap_height(b, tw_ - 32, 12, 400, 1.4) for _, _, b in tiles) + 78
    for i, (n, label, body) in enumerate(tiles):
        x = 28 + i * (tw_ + 16)
        f.rect(x, y, tw_, th_, SURFACE, rx=8, stroke=AXIS, sw=1.2)
        f.text(x + 16, y + 40, str(n), 28, INK, 650)
        f.text(x + 16 + tw(str(n), 28, 650) + 10, y + 40, label, 12.5, INK, 600)
        f.wrap(x + 16, y + 64, body, tw_ - 32, 12, INK2, 400, 1.4)
    f.close(y + th_ + 4)
    save(f, "evidence")


FIGS = [fig_overview, fig_pipeline, fig_thresholds, fig_blocs, fig_offices, fig_powermap,
        fig_legislation, fig_president, fig_formation, fig_amendment, fig_special_order,
        fig_hierarchy, fig_coverage, fig_deadlines, fig_referendum, fig_rights, fig_crossrefs,
        fig_collisions, fig_issues, fig_goedel, fig_evidence, fig_proofmap]

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    want = sys.argv[1:]
    for fn in FIGS:
        if not want or fn.__name__[4:] in want:
            fn()
