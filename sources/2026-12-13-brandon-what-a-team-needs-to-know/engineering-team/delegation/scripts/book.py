#!/usr/bin/env python3
"""Build a stand-alone, offline research reader from the checked-out source.

Requires markdown-it-py 3.x, Node, KaTeX 0.16.22 and the built lab.
The browser needs no dependencies, server, fetch requests or local storage.
"""
from collections import OrderedDict
from copy import deepcopy
import tempfile
from pathlib import Path
import html
import json
import posixpath
import re
import subprocess
from urllib.parse import unquote
from markdown_it import MarkdownIt

ROOT = Path(__file__).resolve().parents[1]
dest = ROOT.parent / "engineering-team-report.html"
here = Path(__file__).resolve().parent
md = MarkdownIt("commonmark", {"html": False, "linkify": False}).enable("table")
names = """
REPORT README Pilot Lab ResearchMap Proofs Architecture Agreement Synthesis Portfolio Communication Direction
Feedback Frontiers Capacity Dynamics Invalidation Handoff Memory Migration Reliability Overlap Timing Relay
Settlement CheckOrder Publicity ThreeClocks Renewal Provenance StartingPoint
""".split()
def chapter(n):
    return ("" if n in ["REPORT","README"] else "docs/")+n+".md"
order=[chapter(k) for k in names]
assert set(order)=={p.relative_to(ROOT).as_posix() for path in [ROOT,ROOT/"docs"] for p in path.glob("*.md")}
docs = OrderedDict((n,(ROOT/n).read_text()) for n in order)
sources={p.relative_to(ROOT).as_posix():p.read_text() for f in ["*.lean","Delegation/*.lean","scripts/*.py","lakefile.toml","lean-toolchain"] for p in sorted(ROOT.glob(f))}
paths=sorted((ROOT/"examples").glob("*.json"))
results=json.loads(subprocess.check_output([ROOT/".lake/build/bin/lab","--batch",*paths],cwd=ROOT))
examples={p.relative_to(ROOT).as_posix():[json.loads(p.read_text()),out] for p,out in zip(paths,results,strict=True)}
all_files=set(docs)|set(sources)|set(examples)
math=[]
def protect(m):
    if m[1] is not None:return m[0]
    display=m[2] is not None
    expr=(m[2] if display else m[3]).strip()
    math.append([expr,display])
    return f"MATHFORMULA{len(math)-1}ENDMATH"
pattern=re.compile(r"(\x60{3}[\s\S]*?\x60{3}|\x60[^\x60\n]*\x60)|\$\$([\s\S]*?)\$\$|\$([^$\n]+?)\$")
protected={p:pattern.sub(protect,txt) for p,txt in docs.items()}
node="""const katex=require('katex');
const expressions=JSON.parse(require('fs').readFileSync(0,'utf8'));
process.stdout.write(JSON.stringify(expressions.map(([tex,display])=>{
 try{return katex.renderToString(tex,{displayMode:display,throwOnError:true,output:'mathml',strict:'ignore',trust:false})}
 catch(err){throw new Error(tex+' '+err.message)}
})))"""
formulas=json.loads(subprocess.check_output(["node","-e",node],input=json.dumps(math),text=True))
contents={}
links=[]
titles={}
def resolve(file,link):
    if link.startswith(("https://","http://")):return link
    target,_,anchor=unquote(link).partition("#")
    path=posixpath.normpath(posixpath.join(posixpath.dirname(file),target)) if target else file
    if path not in all_files:raise ValueError(f"{file}: target missing {path}")
    if anchor.startswith("L"):
        n=int(anchor[1:])
        assert 1<=n<=len(sources[path].splitlines()),(file,path,n)
    links.append([file,path,anchor])
    return "#"+path+("@"+anchor if anchor else "")
for file,txt in protected.items():
    headings=[]
    tokens=md.parse(txt)
    for index,token in enumerate(tokens):
        if token.type=="heading_open":
            ident="h"+str(len(headings)+1)
            token.attrSet("id",ident)
            label=tokens[index+1].content.replace(chr(96),"")
            headings.append([int(token.tag[1:]),ident,label])
        if token.type=="inline":
            for kid in token.children or []:
                if kid.type=="link_open":
                    href=resolve(file,kid.attrGet("href"))
                    kid.attrSet("href",href)
                    if not href.startswith("#"):
                        kid.attrSet("target","_blank")
                        kid.attrSet("rel","noreferrer noopener")
    raw=md.renderer.render(tokens,md.options,{})
    raw=re.sub("MATHFORMULA([0-9]+)ENDMATH",lambda m:formulas[int(m[1])],raw)
    if "MATHFORMULA" in raw:raise ValueError(file)
    raw=raw.replace("<table>",'<div class="tablebox"><table>').replace("</table>","</table></div>")
    contents[file]={"html":raw,"headings":headings,"words":len(docs[file].split())}
    titles[file]=headings[0][-1]
    assert len(headings)>0
proofs=re.findall(r"\[\x60([^\x60]+)\x60\]\(\.\./(Delegation/\w+\.lean)#L(\d+)\)",docs["docs/Proofs.md"])
assert len(proofs)==sum(1 for line in docs["docs/Proofs.md"].splitlines() if line.startswith("| ["))
experiment=(ROOT/"docs/Experiment.html").read_text()
series=json.loads(re.search(r"const series=(.*?);\n",experiment,re.S)[1])
for k,n in [('silentlive','design'),('silentonly','design-present'),('cleanlive','design-clean'),('taggedlive','design-tagged')]:
    actual=examples[f"examples/{n}.json"][1]
    assert all(actual[j]==v for j,v in series[k].items())
# Check the two extra current-only variants shown in the interactive figure.
with tempfile.TemporaryDirectory() as tmp:
    for key,name in [("cleanonly","design-clean"),("taggedonly","design-tagged")]:
        q=deepcopy(examples["examples/"+name+".json"][0])
        q["input"]["trials"]=[]
        q["input"]["job"]["events"]=[]
        for s in q["input"]["job"]["states"]:s["next"]=[]
        temp=Path(tmp)/"trial.json"
        temp.write_text(json.dumps(q))
        actual=json.loads(subprocess.check_output([ROOT/".lake/build/bin/lab",temp],cwd=ROOT))
        assert all(actual[j]==v for j,v in series[key].items())
bundle={"order":order,"pages":contents,"titles":titles,"sources":sources,
        "examples":examples,"proofs":proofs,"experiment":experiment}
def serialize(data):
    return json.dumps(data,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c").replace("\u2028",r"\u2028").replace("\u2029",r"\u2029")
template=(here/"reader.html").read_text()
assert template.count("<!--BOOK-->")==1
dest.write_text(template.replace("<!--BOOK-->",serialize(bundle)))
print(f"Built {dest.name}. {len(contents)} chapters, {len(formulas)} formulas, {len(proofs)} theorem links, {len(links)} local links, {len(examples)} example runs and {len(sources)} source files.")

