\begin{asy}
  pair A = dir(130);
  pair B = dir(210);
  pair C = dir(330);
  pair I = incenter(A, B, C);
  pair P = extension(A, I, B, C);
  pair Q = extension(B, I, A, C);

  dot("$A$", A, dir(A));
  dot("$B$", B, dir(B));
  dot("$C$", C, dir(C));
  dot("$P$", P, dir(P));
  dot("$Q$", Q, dir(Q));

  draw(A--B--C--cycle);
  draw(A--P);
  draw(B--Q);

  label("$30^\circ$", A+0.3*dir((pair)incenter(B,A,P)-A));
  label("$30^\circ$", A+0.3*dir((pair)incenter(P,A,C)-A));
  label(rotate(-20)*"$120^\circ-2x$", C+0.3*dir((pair)incenter(A,C,B)-C));
  label("$x$", B+0.2*dir((pair)incenter(C,B,Q)-B));
  label("$x$", B+0.2*dir((pair)incenter(Q,B,A)-B));
\end{asy}
