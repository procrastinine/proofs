# /// script
# requires-python = ">=3.11"
# dependencies = ["pikepdf>=10,<11"]
# ///
"""Typeset the papers from the shared text and check the links between them.

Run with uv run build.py from this directory. Each introduction starts
with the section ranges and headings used in that paper's contents.
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import pikepdf


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BOOK = ROOT / "su3-kpz.tex"
GUIDE = "00-overview"


def read(path):
    return path.read_text(encoding="utf8")


def write(path, contents):
    path.write_text(contents, encoding="utf8")


def sections(spec):
    for term in spec.split(","):
        start, _, end = term.strip().partition("-")
        if not end:
            yield start
        elif start.isnumeric():
            yield from map(str, range(int(start), int(end) + 1))
        else:
            yield from map(chr, range(ord(start), ord(end) + 1))


def introductions():
    files = {GUIDE: ([], read(HERE / f"{GUIDE}.tex"))}
    for path in sorted(HERE.glob("*.tex")):
        body = read(path)
        groups = []
        while body.startswith("% Sections "):
            first, _, body = body.partition("\n")
            spec, heading = first[11:].split(" | ")
            groups.append((list(sections(spec)), heading))
        if groups:
            files[path.stem] = (groups, body)
    return files


def source(papers):
    """Keep all numbered sections, introductory text between parts and sections,
    and all appendix sections. The front matter has its own reading guide."""
    text = read(BOOK)
    preamble = text[:text.index(r"\title{")].replace(
        r"\usepackage[colorlinks", "\\usepackage{xr-hyper}\n" + r"\usepackage[colorlinks"
    )
    main = text[text.index(r"\part{"):text.index(r"\appendix")]
    main = main[:main.index(r"\part*{Discussion}")] + main[main.index(r"\section{Comparison with the literature}"):]
    appendix = text[text.index(r"\section{Current and moment bounds"):text.index(r"\begin{thebibliography}")]
    chunks = {}
    for body, is_appendix in [(main, False), (appendix, True)]:
        marks = list(re.finditer(r"^\\(part|section)\{", body, re.M))
        number, intro, part = 0, "", 0
        for i, mark in enumerate(marks):
            snippet = body[mark.start():marks[i+1].start() if i+1 < len(marks) else len(body)]
            if mark[1] == "part":
                part += 1
                name = re.search(r"\\label\{(part:[^}]+)\}", snippet)[1]
                intro = (rf"\setcounter{{part}}{{{part-1}}}\refstepcounter{{part}}\label{{{name}}}" +
                         "\n" + snippet.partition("\n")[2])
                continue
            key = chr(65 + number) if is_appendix else str(number + 1)
            counters = rf"\setcounter{{section}}{{{number}}}"
            if is_appendix and r"\begin{longtable}" in snippet:
                tables = main.count(r"\begin{table}")
                counters += rf"\setcounter{{table}}{{{tables}}}"
            chunks[key] = counters + "\n" + intro + snippet
            number += 1
            intro = ""
    assigned = Counter(key for groups, _ in papers.values() for keys, _ in groups for key in keys)
    if assigned != Counter(chunks.keys()):
        raise ValueError(f"Each section needs one paper. Check {assigned - Counter(chunks.keys())}"
                         f" and {Counter(chunks.keys()) - assigned}.")
    bibliography = text.split(r"\begin{thebibliography}", 1)[1].split(r"\end{thebibliography}", 1)[0]
    items = {}
    for item in re.split(r"(?m)^\\bibitem\{", bibliography)[1:]:
        items[item.split("}", 1)[0]] = r"\bibitem{" + item.strip()
    start = text.index(r"\phantomsection\label{un:guide}")
    measurements = text[start:text.index(r"\end{cover}", start) + len(r"\end{cover}")]
    return preamble, chunks, items, measurements


def references(body, items):
    used = set()
    for cite in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
        used.update(key.strip() for key in cite.split(","))
    if not used:
        return ""
    if used - items.keys():
        raise ValueError(f"Missing bibliography entries {used - items.keys()}")
    return "\n".join([r"\begin{thebibliography}{99}",
                      *(item for key, item in items.items() if key in used),
                      r"\end{thebibliography}"])


def make_tex(name, papers, material, external):
    preamble, chunks, items, measurements = material
    groups, front = papers[name]
    pieces = [front.replace(r"\measurementguide", measurements)]
    if groups:
        pieces.append(r"\papercontents")
    in_appendix = False
    for keys, heading in groups:
        pieces.append(rf"\paperdivision{{{heading}}}")
        for key in keys:
            if key.isalpha() and not in_appendix:
                pieces.append(r"\appendix")
                in_appendix = True
            pieces.append(chunks[key])
    body = "\n".join(pieces)
    parts = [preamble, read(HERE / "format.tex")]
    if external:
        parts += [rf"\externaldocument[][nocite]{{ref-{other}}}[{other}.pdf]"
                  for other in papers if other != name]
    parts += [rf"\def\papername{{{name}}}\paperstyle", r"\begin{document}", body,
              references(body, items), r"\end{document}"]
    return "\n".join(parts) + "\n"


def typeset(directory, name, tex):
    write(directory / f"{name}.tex", tex)
    result = subprocess.run(["pdflatex", "-file-line-error", "-halt-on-error",
                             "-interaction=nonstopmode", name + ".tex"],
                            cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f"{name} failed\n{result.stdout.decode(errors='replace')[-1600:]}")


def symbols(aux):
    """Only import labels. Bibliographies and page numbers are local to each paper."""
    return "".join(line for line in read(aux).splitlines(keepends=True)
                   if line.startswith(r"\newlabel{"))


def labels(contents):
    result = {}
    for match in re.finditer(r"^\\newlabel\{([^}]+)\}\{\{(.*?)\}\{\d+\}", contents, re.M):
        if "@cref" not in match[1]:
            if match[1] in result:
                raise ValueError(f"Duplicate label {match[1]}")
            result[match[1]] = match[2]
    return result


def check_labels(directory, papers, book_aux):
    expected = labels(symbols(book_aux))
    for key in ["book:models", "un:contents", "part:groups"]:
        expected.pop(key)
    found = {}
    for slug in papers:
        local = labels(symbols(directory / f"{slug}.aux"))
        if found.keys() & local.keys():
            raise ValueError(f"Repeated labels in {slug}: {found.keys() & local.keys()}")
        found.update(local)
    missing = {key: (val, found.get(key)) for key, val in expected.items() if found.get(key) != val}
    if missing:
        raise ValueError(f"Unmatched labels in the collected edition: {list(missing.items())[:12]}")


def log_errors(log):
    return [line for line in read(log).splitlines() if re.search(
        r"undefined|multiply defined|referenced but does not exist|^Overfull|^Missing character|"
        r"^LaTeX Warning:|^Package (?!amsmath)\S+ Warning:|^! |destination with the same", line, re.I)]


def build(directory, papers, book_aux):
    material = source(papers)
    for figure in re.findall(r"\\includegraphics(?:\[.*?\])?\{(.*?)\}", read(BOOK)):
        shutil.copyfile(ROOT / figure, directory / figure)
    # One initial pass creates the shared label dictionary. Each paper then
    # imports only the other dictionaries, avoiding circular inclusions.
    for run in range(6):
        print(f"Typesetting pass {run+1}", flush=True)
        changed = False
        for slug in papers:
            typeset(directory, slug, make_tex(slug, papers, material, run > 0))
        for slug in papers:
            ref = directory / f"ref-{slug}.aux"
            content = symbols(directory / f"{slug}.aux")
            if not ref.exists() or content != read(ref):
                changed = True
            write(ref, content)
        if run >= 2 and not changed:
            break
    else:
        raise ValueError("Cross-references have not stabilized")
    errors = {slug: rows[:10] for slug in papers if (rows := log_errors(directory / f"{slug}.log"))}
    if errors:
        raise ValueError(f"Typesetting problems: {errors}")
    check_labels(directory, papers, book_aux)


def named_destinations(tree):
    for kid in tree.get("/Kids", []):
        yield from named_destinations(kid)
    entries = tree.get("/Names", [])
    for i in range(0, len(entries), 2):
        yield str(entries[i]), entries[i+1]


def bookmarks(node):
    item = node.get("/First")
    while item is not None:
        yield item
        yield from bookmarks(item)
        item = item.get("/Next")


def check_front(slug, papers, names):
    """Keep each opening and the local contents on a single page."""
    if slug == BOOK.stem:
        expected = {"overview.0": 1, "readingguide.0": 2, "measurements.0": 3, "section.1": 4}
    elif slug == GUIDE:
        expected = {"overview.0": 1}
    else:
        groups, front = papers[slug]
        first = groups[0][0][0]
        expected = {"start.0": 1}
        if r"\measurementguide" in front:
            expected["measurements.0"] = 2
        expected["contents.0"] = len(expected) + 1
        expected[f"section.{first}"] = expected["contents.0"] + 1
    for dest, page in expected.items():
        if names.get(dest) != page:
            raise ValueError(f"{slug}: expected {dest} on p. {page}, found {names.get(dest)}")


def verify(directory, papers):
    """Check bookmarks, internal destinations and both ends of every paper-to-paper link."""
    targets, edges = {}, []
    page_count = {}
    for slug in papers:
        filename = slug + ".pdf"
        with pikepdf.open(directory / filename) as pdf:
            page_count[filename] = len(pdf.pages)
            ids = {p.objgen: i for i, p in enumerate(pdf.pages, start=1)}
            names = {}
            for name, entry in named_destinations(pdf.Root.Names.Dests):
                dest = entry.D if isinstance(entry, pikepdf.Dictionary) else entry
                if dest[0].objgen not in ids:
                    raise ValueError(f"{filename} has no page for {name}")
                names[name] = ids[dest[0].objgen]
            targets[filename] = names
            check_front(slug, papers, names)
            for item in bookmarks(pdf.Root.Outlines):
                dest = str(item.get("/Dest", item.get("/A", {}).get("/D")))
                if dest not in names:
                    raise ValueError(f"Broken bookmark in {filename}: {item.Title} to {dest}")
            for i, page in enumerate(pdf.pages, start=1):
                for annot in page.get("/Annots", []):
                    if annot.get("/Subtype") != "/Link":
                        continue
                    action = annot.get("/A", {})
                    kind = action.get("/S")
                    if kind == "/URI":
                        url = str(action.URI)
                        if ".pdf" in url and not url.startswith(("http:", "https:")):
                            raise ValueError(f"Unexpected local URL on {filename} p. {i}: {url}")
                        continue
                    if kind == "/GoToR":
                        target = action.F
                        if isinstance(target, pikepdf.Dictionary):
                            target = target.F
                        edges.append((filename, i, str(target), str(action.D)))
                    elif kind == "/GoTo" or "/Dest" in annot:
                        dest = action.D if kind == "/GoTo" else annot.Dest
                        if isinstance(dest, pikepdf.Array):
                            if dest[0].objgen not in ids:
                                raise ValueError(f"Broken link on {filename} p. {i}")
                        elif str(dest) not in names:
                            raise ValueError(f"Unknown destination {dest} on {filename} p. {i}")
                    else:
                        raise ValueError(f"Unexpected link type {kind} on {filename} p. {i}")
    for source, page, target, name in edges:
        if name not in targets.get(target, {}):
            raise ValueError(f"Broken link on {source} p. {page} to {target} / {name}")
    guide = GUIDE + ".pdf"
    if guide in targets:
        if page_count[guide] != 1:
            raise ValueError("The overview must fit on one page")
        others = set(targets) - {guide}
        missing = others - {t for s, _, t, dest in edges if s == guide and targets[t][dest] == 1}
        back = others - {s for s, p, t, _ in edges if t == guide and p == 1}
        if missing or back:
            raise ValueError(f"Missing overview links to {missing} or from {back}")
        print(f"Checked {len(edges)} links between papers.")
    for name, pages in page_count.items():
        print(f"{name:34s} {pages:4d} {'page' if pages == 1 else 'pages'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the published PDF links")
    parser.add_argument("--output", type=Path, default=HERE, help="destination for the PDFs")
    parser.add_argument("--book-aux", type=Path, help="use an existing su3-kpz.aux from the same source")
    args = parser.parse_args()
    papers = introductions()
    if args.check:
        source(papers)
        verify(args.output, papers)
        verify(ROOT, [BOOK.stem])
        return
    with TemporaryDirectory(prefix="spin-papers-") as work:
        directory = Path(work)
        aux = args.book_aux
        if aux is None:
            (directory / "papers").mkdir()
            for fragment in ["format.tex", f"{GUIDE}.tex"]:
                shutil.copyfile(HERE / fragment, directory / "papers" / fragment)
            for figure in re.findall(r"\\includegraphics(?:\[.*?\])?\{(.*?)\}", read(BOOK)):
                shutil.copyfile(ROOT / figure, directory / figure)
            typeset(directory, "su3-kpz", read(BOOK))
            aux = directory / "su3-kpz.aux"
        build(directory, papers, aux)
        verify(directory, papers)
        args.output.mkdir(parents=True, exist_ok=True)
        for slug in papers:
            shutil.copyfile(directory / f"{slug}.pdf", args.output / f"{slug}.pdf")


if __name__ == "__main__":
    main()
