"""Sanity, consistency and product checks. See replication/README.md for the evidence levels."""
from collections import Counter
import csv
from fractions import Fraction as F
import json
from math import cos, hypot, isclose, isfinite, log, pi, sin, sqrt
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

import pypdf

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"replication"/"data"
PAPER = ROOT/"paper"
PDF = PAPER/"first-return.pdf"
BUILD = ROOT/"build"
FORMAL = r"(theorem|proposition|lemma|corollary|definition|construction)"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_table(file):
    with file.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def exact():
    """Check the reported finite ranges, both grids and exact parameter values."""
    table = [
        ("negative-3", "1/80", ".6519440312", ".6519440313", -1),
        ("negative-4", "1/80", ".6358731511", ".6358731512", -1),
        ("negative-5", "1/80", ".5988402016", ".5988402017", -1),
        ("negative-5", "1/64", ".5988904605", ".5988904606", 1),
        ("complex-3/2", "1/64", "2.6986730540", "2.6986730541", None),
        ("complex-9/4", "1/64", "3.0272413391", "3.0272413392", None),
        ("rotation-18", "1/40", "-0.4253197182", "-0.4253197181", 1)]
    starts = ["-0.3060526353", "-0.3060526352", "0", "0.3062431213", "0.3062431214", "1"]
    steps = ([341, 339, 334, 334, 731, 773, 206], [426, 423, 417, 417, 913, 966, 256])
    tiny = []
    appendix = (PAPER/"finite.tex").read_text()
    for i, suffix in enumerate(("", "_refined")):
        d = json.loads((DATA/f"bounds{suffix}.json").read_text())
        rule = d["affine"]
        require([rule[k] for k in ("digits", "degree", "mesh")] ==
                ([220, 175, 128], [240, 191, 160])[i], "Wrong affine settings")
        for j, (hit, row) in enumerate(zip(d["first_hits"], table, strict=True)):
            vals = tuple(hit[key] for key in ("case", "eps", "lower", "upper", "last_sign"))
            require(vals == row and hit["steps"] == steps[i][j], "Wrong case or first-hit interval")
            a = -3 if vals[0].startswith("complex") else -2
            for side in ("lower", "upper"):
                require((F(hit[side])-a)/F(hit["eps"]) == F(hit["time_"+side]), "Physical time")
                require(hit[side] in appendix, "Missing first-hit endpoint in article")
        endpoints = d["merger"]["endpoint_checks"]
        for j, row in enumerate(endpoints):
            expected = ((-63690, -63689), (55416, 55417))[j]
            require((row["lower_times_1e15"], row["upper_times_1e15"]) == expected and
                    row["steps"] == (339, 424)[i] and row["sign"] == 2*j-1 and
                    row["d"] == (".0932737814", ".0932737815")[j], "Triple sign enclosure")
        require(len(endpoints) == 2 and d["merger"]["eps"] == "1/128", "Merger settings")
        contact = d["contact"]
        require(contact["even_degree"] == (400, 426)[i] and
                [contact[k] for k in ("small_d", "large_d", "lower", "upper")] ==
                ["0.0282094791", "0.0282094800", "0.03772392214", "0.03772392215"],
                "Scalar contact data")
        v = d["sensitive"]
        require(v["epsilon"] in appendix and v["nu0"] in appendix and v["displacement"] == "1e-36",
                "Frequency digits")
        samples = v["sample_bounds"]
        require([r["t"] for r in samples] == starts, "Frequency knots")
        for j, row in enumerate(samples):
            lo, hi = (row["norm_"+side+"_times_1e15"] for side in ("lower", "upper"))
            require(0 < lo <= hi and row["steps"] == (896, 1120)[i], "Frequency samples")
            require(lo > 10**15 if j in (0, 4, 5) else hi < 10**15, "Frequency norm sign")
            if j == 2:
                require(hi < 10**12, "Center is too large")
            if j == 5:
                require(3*10**15 < lo <= hi < 4*10**15, "Right comparison sample")
        hit = v["hit"]
        require(hit["lower"] == "3.9876602074" and hit["upper"] == "3.9876602075" and
                hit["steps"] == (896, 1120)[i], "Nearby first hit")
        tiny.append([(r["norm_lower_times_1e15"], r["norm_upper_times_1e15"]) for r in samples])
        c = json.loads((DATA/f"clock{suffix}.json").read_text())
        require((c["steps"], c["degree"], c["digits"], c["mesh"], c["majorant_radius"]) ==
                ((531, 100, 90, "1/200", 5), (664, 110, 105, "1/250", 6))[i], "Clock settings")
        require(c["x"] == ["0.64703097837", "0.64703097838"] and
                c["time"] == ["108.652428711", "108.652428713"] and
                c["z_over_eps"] == ["0.04419578951", "0.04419578958"], "Clock brackets")
        for key in ("x", "time", "z_over_eps"):
            require(all(value in appendix for value in c[key]), "Missing clock bound")
    require(tiny[0] == tiny[1], "Rounded enclosures on the two frequency grids disagree")
    print("Exact records agree on both grids, including the six narrow frequency tests.")


def values(name, size):
    rows = read_table(DATA/(name+".csv"))
    require(len(rows) == size, f"Record count for {name}")
    for row in rows:
        for k, v in row.items():
            if k == "case" or (k == "profile_diff" and v == ""):
                continue
            row[k] = float(v)
            require(isfinite(row[k]), f"Nonfinite {name}/{k}")
    return rows


def floating():
    """Check normalizations, solver repeats and the values reported in the text."""
    merge = values("merging_zeros", 5)
    for a, power in zip(merge, range(4, 13, 2), strict=True):
        q0 = -log(2*sqrt(pi))
        require(a["exponent"] == power and abs(a["residual"]) < 2e-11 and
                abs(a["repeated_residual"]/a["slope"]) < .01*abs(a["predicted_shift"]),
                "Merger solve")
        require(isclose(a["z"]**2, a["q"]+log(1/a["eps"])/2) and
                isclose(a["shift_ratio"], (a["q"]-q0)/(-a["h"]/(2*a["z"])), rel_tol=1e-7),
                "Merger scaling")
    require([round(a["shift_ratio"], 3) for a in merge[::4]] == [1.715, 1.210], "Figure 3")
    models = {a["case"]: a for a in values("signed_actions", 5)}
    require(set(models) == {"3", "4", "5", "6", "asymmetric"}, "Missing chain")
    for a in models.values():
        k = a["k"]
        require(abs(a["imaginary"]-a["positive"]*sin(2*pi/k)) < 2e-12 and
                abs(a["shift"]-pi*(1-1/k)) < 2e-12 and
                abs(a["eigen_real"]-a["real_finite"]) < 4e-10 and
                abs(a["eigen_imag"]-a["imaginary"]) < 4e-10, "Action quadratures")
    require(round(models["4"]["positive"], 5) == 1.61739 and
            round(models["4"]["finite_prefactor"], 5) == .58025, "Figure 4 constants")
    data = values("signed_oscillations", 197)
    for a in data:
        t = a["inverse_eta"]
        m = models[a["case"]]
        err = a["actual"]-cos(t*m["imaginary"]+m["shift"])
        require(abs(a["error_over_eta"]-t*err) < 1e-10 and
                abs(a["abs_error"]-abs(err)) < 1e-11 and a["tol_diff"] < 1e-7,
                "Signed comparison")
    print(f"Five merger roots. For {len(data)} oscillatory tests the largest absolute error"
          f" divided by eta is {max(abs(a['error_over_eta']) for a in data):.9f}.")
    profiles = values("contact_profiles", 1584)
    for d in (40, 160):
        pp = [a for a in profiles if a["denominator"] == d]
        require(len(pp) == 792 and all(a["x"] < b["x"] for a, b in zip(pp, pp[1:])),
                "Profile sampling")
        require(abs(hypot(pp[-1]["u"], pp[-1]["z"])-.25) < 1e-9 and
                max(hypot(a["u"], a["z"]) for a in pp[:-1]) < .25, "Profile values")
    frozen = values("contact_frozen", 1)[0]
    require(max(v for k, v in frozen.items() if k.endswith("_diff")) < 1e-8, "Frozen repeat")
    vec, coeff = values("contact_vector", 8), values("contact_prefactor", 8)
    for d, (a, b) in zip((40, 100, 160, 250, 400, 640, 1000, 1600),
                         zip(vec, coeff, strict=True), strict=True):
        require(a["denominator"] == b["denominator"] == d and
                abs(hypot(a["u_hit"], a["z_hit"])-.25) < 1e-9, "Collocation endpoint")
        require(max(v for k, v in a.items() if k.endswith("_diff") and v != "") < 1e-7,
                "Collocation repeat")
        require(abs(b["clock_excess"]-(a["clock_excess"]-a["clock_limit"])/a["epsilon"]) < 1e-7
                and b["B_predicted"] == frozen["B"], "Clock unit conversion")
    require((round(a["branch_action"], 6), round(a["derivative_action"], 6),
             round(b["B_shooting"], 6), round(b["B_predicted"], 6),
             round(b["clock_excess"], 5), round(b["clock_prediction"], 5)) ==
            (.003768, .003765, .541409, .540895, 6.27116, 6.26955), "Reported vector example")
    print("Eight vector contacts, two plotted profiles and the frozen-branch comparison passed.")


def text_of(name):
    return subprocess.check_output(["pdftotext", "-raw", str(name), "-"]).decode("utf-8")


def text_bounds(path, count):
    """Check word boxes and reject broken character maps in Poppler's XML."""
    raw = subprocess.check_output(["pdftotext", "-bbox", str(path), "-"])
    pages = ET.fromstring(raw).findall(".//{*}page")
    require(len(pages) == count, "Bounding box page count")
    if path == PDF:
        require(all(symbol in raw.decode("utf-8") for symbol in "ℝℂ∫∑∏⌈⌉⌊⌋√"),
                "Missing mathematical character mapping")
    for page in pages:
        width, height = (float(page.get(k)) for k in ("width", "height"))
        words = page.findall(".//{*}word")
        require(words, f"Page with no text in {path.name}")
        for word in words:
            x0, y0, x1, y1 = (float(word.get(k)) for k in ("xMin", "yMin", "xMax", "yMax"))
            require(0 <= x0 <= x1 <= width and 0 <= y0 <= y1 <= height,
                    f"Text outside page in {path.name}")


def printed_targets(pages, records, heads):
    """Use printed pages as the check on the concordance, including page breaks."""
    kinds = {key: kind.capitalize() for kind, key in heads}
    targets = {}
    for row in records:
        labels = row["article_labels"].split()
        locators = row["article_targets"].split(" / ") if row["article_targets"] else []
        for key, target in zip(labels, locators, strict=True):
            require(targets.setdefault(key, target) == target, f"Conflicting targets for {key}")
    for key, target in targets.items():
        parsed = re.fullmatch(r"(\S+) (\S+) \(p\. (\d+)\)", target)
        require(parsed is not None, "Malformed location " + target)
        kind, number, page = parsed.groups()
        page = int(page)
        require(1 <= page <= len(pages), "Page outside article " + target)
        if key.startswith("eq:"):
            expected, pattern = "Eq.", r"\(" + re.escape(number) + r"\)"
        elif key.startswith("sec:"):
            expected, pattern = "Section", r"Appendix " + re.escape(number) + r"\."
        else:
            expected = kinds[key]
            pattern = r"(?m)^ *" + expected + r"\s+" + re.escape(number) + r"\."
        require(kind == expected and re.search(pattern, pages[page-1]),
                "Check printed location " + target)
    print(f"All {len(targets)} distinct concordance targets found on the stated printed pages.")


def article():
    files = list(PAPER.glob("*.tex"))
    source = "\n".join(f.read_text(encoding="utf-8") for f in files)
    inputs = re.findall(r"\\input\{([^}]+)\}", source)
    require(Counter(inputs) == Counter(f.stem for f in files if f.stem != "first-return"),
            "LaTeX input coverage")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    require(len(set(labels)) == len(labels) and set(refs) <= set(labels), "Source labels")
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    cites = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", source)
    require(set(cites) == set(bib) and len(set(bib)) == len(bib), "Citation coverage")
    abstract = source.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    require(len(abstract.split()) <= 150, "Abstract length")
    heads = re.findall(r"\\begin\{"+FORMAL+r"\}[^\n]*?\\label\{([^}]+)\}", source)
    require(len(heads) == len(re.findall(r"\\begin\{"+FORMAL+r"\}", source)), "Statement labels")
    records = read_table(ROOT/"records"/"RESULTS.csv")
    require(len(records) == len({row["frozen_label"] for row in records})
            == len({row["number"] for row in records}) == 78, "Frozen concordance keys")
    require(sum(bool(row["page_59"]) for row in records) == 33 and
            Counter(row["disposition"] for row in records) ==
            {"kept": 36, "combined": 16, "archive": 20, "partial": 6}, "Concordance coverage")
    used = set()
    aux = BUILD/"first-return.aux"
    indexed = {}
    if aux.is_file():
        indexed = {k: n for k, n in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}",
                                                 aux.read_text())}
        require(set(labels) <= set(indexed), "Missing labels in compiled article")
    for row in records:
        require(row["comment"] and row["frozen_source"].startswith("enhanced/paper/") and
                1 <= int(row["page_145"]) <= 145 and int(row["frozen_line"]) >= 1,
                "Concordance source")
        labs = row["article_labels"].split()
        require(not labs if row["disposition"] == "archive" else bool(labs), "Disposition")
        targets = row["article_targets"].split(" / ") if labs else []
        for key, target in zip(labs, targets, strict=True):
            require(key in labels, f"Unknown concordance target {key}")
            if indexed:
                require(target.split()[1] == indexed[key], f"Number mismatch at {key}")
            used.add(key)
    require({key for kind, key in heads} <= used, "Missing destination for an article statement")
    print(f"{len(labels)} unique labels, {len(bib)} cited references, {len(heads)} numbered statements,"
          f" {len(abstract.split())} abstract words. The 78-row concordance has no missing targets.")
    log = BUILD/"first-return.log"
    if log.exists():
        report = log.read_text(errors="replace")
        require(not re.search(r"Warning:|Undefined control|Missing character:|Overfull|^! ",
                              report, re.M), "Inspect final TeX log")
        print("TeX warnings and overflows absent. Underfull box count:", report.count("Underfull"))
    pages = text_of(PDF).rstrip("\f").split("\f")
    printed_targets(pages, records, heads)
    text_bounds(PDF, len(pages))
    raw = "\n".join(pages)
    require("??" not in raw and "Shanghai Institute of Technology" in raw and
            "OpenAI Codex" in raw and all(len(p.strip()) > 60 for p in pages),
            "PDF text, affiliation or disclosure")
    reader = pypdf.PdfReader(PDF, strict=True)
    require(len(reader.pages) == len(pages) and reader.metadata.author == "Haibo Lu",
            "PDF metadata and page count")
    destinations = reader.named_destinations
    actions = Counter()
    for i, page in enumerate(reader.pages, start=1):
        box = page.mediabox
        require(abs(float(box.width)-595.276) < .05 and abs(float(box.height)-841.89) < .05
                and not page.rotation, f"Page {i} is not upright A4")
        for ref in page.get("/Annots", []):
            link = ref.get_object()
            a = link["/A"]
            actions[a["/S"]] += 1
            if a["/S"] == "/GoTo":
                require(a["/D"] in destinations, "Broken internal link")
            else:
                require(a["/S"] == "/URI" and a["/URI"].startswith("https://"), "External URI")
    for dest in destinations.values():
        number = reader.get_destination_page_number(dest)
        require(number is not None and 0 <= number < len(pages), "Destination outside document")
    font_data = subprocess.check_output(["pdffonts", str(PDF)]).decode().splitlines()[2:]
    require(font_data and all(line.split()[-5] == "yes" and "Type 3" not in line
                              for line in font_data), "Font embedding")
    figures = re.findall(r"\\includegraphics(?:\[[^\]]+\])?\{([^}]+)\}", source)
    expected = ["passage", "matching", "interference", "oscillation", "delay"]
    names = {f"figures/{name}.pdf" for name in expected}
    require(len(figures) == len(names) and set(figures) == names ==
            {f"figures/{f.name}" for f in (PAPER/"figures").glob("*.pdf")}, "Figures")
    require({p.stem for p in (ROOT/"diagrams").glob("*.tex")} ==
            {"drawing", "passage", "matching"}, "Schematic sources")
    if indexed:
        for number, label in enumerate(("passage", "matching", "paths",
                                        "oscillation", "threshold"), 1):
            require(indexed["fig:"+label] == str(number), f"Figure number for {label}")
    for fig in figures:
        text_bounds(PAPER/fig, 1)
        item = pypdf.PdfReader(PAPER/fig, strict=True)
        require(len(item.pages) == 1 and not list(item.pages[0].images),
                f"Expected a one-page vector figure in {fig}")
    print("Word bounds, XML text extraction and selected mathematical characters passed.")
    print(f"PDF passed with {len(pages)} A4 pages, {len(font_data)} embedded font entries,"
          f" {len(destinations)} destinations, {actions['/GoTo']} internal and"
          f" {actions['/URI']} external links and {len(figures)} vector figures.")


if __name__ == "__main__":
    exact()
    floating()
    article()
