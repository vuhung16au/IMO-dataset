\begin{asy}
size(6cm);
defaultpen(fontsize(9pt));
int[] a = {0, 6, 5, 7, 4, 3, 8};
for (int i=1; i<=9; ++i) {
  draw((0,i)--(7.2,i), gray+dotted);
}
for (int i=1; i<=7; ++i) {
  draw((i,0)--(i,9.2), gray+dotted);
  if (i <= 5) draw((i,a[i])--(i+1,a[i+1]), red+dashed);
  if (i <= 6) dot("$"+(string) a[i] + "$", (i, a[i]), dir(15), red);
  if (i <= 6) label("$a_{" + (string) i + "}$", (i, 0), dir(-90));
}
draw((-0.2,0)--(7.2,0), black);
draw((0,-0.2)--(0,9.2), black);
\end{asy}
