\begin{asy}
  size(9cm);
  pair A = dir(50);
  pair B = dir(180);
  pair C = dir(0);
  filldraw(B--A--C--cycle, opacity(0.2)+lightyellow, black);
  pair D = 0.6*B + 0.4*C;
  draw(A--D);
  dot("$A$", A, dir(A));
  dot("$B$", B, dir(B));
  dot("$C$", C, dir(C));
  dot("$D$", D, dir(-90));
  markangle("$k\theta$", n=2, radius=16.0, C, D, A, deepgreen);
  markrightangle(B,A,C);
  label("$\le 45^{\circ}$", B+dir(10)*0.3);
\end{asy}
