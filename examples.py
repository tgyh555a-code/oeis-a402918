"""Draw the first three self-overlapping walks directly from their edges."""
from check_walk import trace, crossings, ROOT

def draw(k):
    edges = list(trace(k))
    rows = crossings(edges)
    colors = {1: "pale", 2: "peach"}
    s = [r"\begin{tikzpicture}[x=3.2mm,y=3.2mm,line join=round]",
         r"\path[use as bounding box] (-6.5,-6.5) rectangle (6.5,6.5);"]
    xs, ys = zip(*[(x,y) for x,y,u,v in edges])
    dx, dy = -(max(xs)+min(xs))/2, -(max(ys)+min(ys))/2
    s.append(r"\begin{scope}[shift={(%s,%s)}]" % (dx,dy))
    for y,row in sorted(rows.items()):
        for x in range(min(xs),max(xs)):
            w = sum(j for i,j in row.items() if i>x)
            if w:
                s.append(r"\filldraw[fill=%s,draw=white,line width=.22pt] (%d,%d) rectangle ++(1,1);" % (colors[w],x,y))
    s.append(r"\draw[ink,line width=.76pt] (0,0)"+"".join(f"--({u},{v})" for x,y,u,v in edges)+";")
    s.append(r"\fill[rust] (0,0) circle(1.5pt);")
    s.append(r"\end{scope}\end{tikzpicture}")
    return "\n".join(s)

if __name__ == "__main__":
    tex = "\n".join(r"\newcommand{\walk%s}{%s}" % (name,draw(k)) for name,k in zip(["A","B","C"],[5,6,7]))
    (ROOT/"examples.tex").write_text(tex+"\n",encoding="utf8")
