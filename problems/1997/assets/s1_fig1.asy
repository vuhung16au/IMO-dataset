\begin{asy}
  size(8cm);
  pair A = (0,5);
  pair B = (9,0);
  pair M = midpoint(A--B);
  for (int i=0; i<=5; ++i) {
    draw((0,i)--(9,i), gray);
  }
  for (int j=0; j<=9; ++j) {
    draw((j,0)--(j,5), gray);
  }
  dot("$M$", M, dir(50));
  dot("$A$", A, dir(90));
  dot("$B$", B, dir(0));
  dot("$C$", (0,0), dir(180));
  filldraw(A--B--(0,0)--cycle, opacity(0.1)+yellow, black+1.5);
  pair P = (0,2.5);
  pair Q = (9,2.5);
  dot("$P$", P, dir(180));
  dot("$Q$", Q, dir(0));
  draw(P--Q--B, blue+1.5);
\end{asy}
