\begin{asy}
unitsize(0.75cm);
usepackage("chessfss");

for (int i=1; i<=4; ++i) {
  draw((0,i)--(5,i), gray);
  draw((i,0)--(i,5), gray);
}
draw(box( (0,0),(5,5) ), black);

filldraw(box((1.1,2.1),(2.9,3.9)), opacity(0.2)+palered, red+1);
filldraw(box((1.1,0.1),(2.9,1.9)), opacity(0.2)+lightgreen, blue+1);
label("\WhiteRookOnBlack", (1.5,4.5));
\end{asy}
