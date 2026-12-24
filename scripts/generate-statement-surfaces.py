"""Generate the standalone Challenge and matching Solution from pinned frozen signatures."""
from pathlib import Path
import re, json, csv, hashlib
root=Path(__file__).resolve().parents[1]
frozen=root/"UniformLSI/Frozen"
ledger=list(csv.DictReader((root/"docs/MODULE-PROVENANCE.tsv").open(),delimiter="\t"))
# The historical ledger records the exact 4.34.1 export. One explicit
# Mathlib 4.35.0 API adaptation is recorded separately, with both hashes.
port = {
    "UniformLSI/Lib/Mobile/ChartQuadEx.lean": (
        "5c427fe280efe822db1cd4ce6244bcf08f9dc2315e9a2c5c8ec267be649682db",
        "80a2b47a87822fc591135af112065e2fe74dc18f83bc83a30b1cb22f2cd96406",
    ),
}
for row in ledger:
    p=root/row["path"]
    expected = row["export_sha256"]
    if row["path"] in port:
        original, repaired = port[row["path"]]
        assert original == expected, p
        expected = repaired
    assert hashlib.sha256(p.read_bytes()).hexdigest() == expected, p
assert len(ledger)==381
rows=list(csv.DictReader((root/"docs/DECLARATION-PRESERVATION.tsv").open(),delimiter="\t"))
defs={Path(r["module_file"]).stem for r in rows if r["kind"]=="definition"}
theorem_rows=[r for r in rows if r["kind"]=="theorem"]
assert len(defs)==20 and len(theorem_rows)==11
seen=set(); parts=[]
def body(f):
    return f.read_text().split("namespace UniformLSI\n",1)[1].split("\nend UniformLSI",1)[0].strip()
def visit(stem):
    if stem in seen: return
    f=frozen/(stem+".lean")
    for dep in re.findall(r"^public import UniformLSI\.Frozen\.(\w+)",f.read_text(),re.M):
        assert dep in defs
        visit(dep)
    seen.add(stem);parts.append(body(f))
for stem in sorted(defs):visit(stem)
header="module\n\n"+"".join(f"public import {m}\n" for m in [
    "Mathlib.Analysis.Fourier.AddCircleMulti",
    "Mathlib.Analysis.Calculus.Gradient.Basic",
    "Mathlib.Probability.Moments.Variance",
    "Mathlib.Analysis.SpecialFunctions.Gamma.Basic",
    "Mathlib.Analysis.Calculus.ContDiff.Basic",
    "Mathlib.MeasureTheory.Constructions.Pi",
    "Mathlib.MeasureTheory.Measure.WithDensity",
    "Mathlib.MeasureTheory.Function.LpSpace.Basic",
    "Mathlib.MeasureTheory.Integral.Bochner.Basic",
])
context="\n@[expose] public section\n\nopen MeasureTheory ProbabilityTheory\nopen scoped ENNReal NNReal ContDiff\n\nnamespace PalomarUniformLSI\n\n"
definitions="\n\n".join(parts)+"\n\n"
# Compile the exact same closed proposition definitions twice: in the
# independent Challenge and in a canonical-import-only statement module.
# Solution imports the latter before original proof modules, so the raw
# theorem types do not depend on any additional instance search.
statements=[]; challenge=[]; solution=[]
def split_binders(declaration):
    depth=0
    for i,c in enumerate(declaration):
        if c in "([{": depth+=1
        elif c in ")]}": depth-=1
        elif c==":" and depth==0:
            return declaration[:i].rstrip(), declaration[i+1:].strip()
    raise ValueError(declaration)
for row in theorem_rows:
    f=root/row["module_file"]
    b=body(f)
    m=re.search(r"\n\s*by exact UniformLSI\.Provider\.(.+)$",b,re.M)
    assert m, f
    sig=b[:m.start()].rstrip()
    assert sig.endswith(":=")
    name=row["declaration"].split(".")[-1]
    comment, declaration=sig.split("theorem "+name,1)
    binders, proposition=split_binders(declaration[:-2].strip())
    statements.append(comment+"def "+name+"Statement : Prop :=\n  ∀ "+binders+",\n    "+proposition)
    challenge.append("theorem "+name+" : "+name+"Statement := by sorry")
    solution.append("theorem "+name+" : "+name+"Statement := by exact @UniformLSI."+name)
end="\n\nend PalomarUniformLSI\n\nend\n"
surface=header+context+definitions+"\n\n".join(statements)
(root/"ULSIStatements.lean").write_text(surface+end)
(root/"ULSIChallenge.lean").write_text(surface+"\n\n"+"\n\n".join(challenge)+end)
imports="".join("public import "+r["module_file"].replace("/",".").removesuffix(".lean")+"\n" for r in theorem_rows)
(root/"ULSISolution.lean").write_text("module\n\npublic import ULSIStatements\n"+imports+context+"\n\n".join(solution)+end)
names=[r["declaration"].replace("UniformLSI.","PalomarUniformLSI.",1) for r in theorem_rows]
(root/"comparator.json").write_text(json.dumps(dict(challenge_module="ULSIChallenge",solution_module="ULSISolution",theorem_names=names,definition_names=[],permitted_axioms=["propext","Quot.sound","Classical.choice"]),indent=2)+"\n")
print(f"Verified {len(ledger)} source digests (one recorded 4.35 compatibility patch); emitted {len(defs)} definitions, {len(names)} theorems.")
print("Challenge size:",len((root/"ULSIChallenge.lean").read_text().splitlines()),(root/"ULSIChallenge.lean").stat().st_size)
