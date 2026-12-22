\begin{asy}
  pair F = dir(157);
  pair C = -F;
  pair B = conj(F);
  pair M = origin;
  pair A = dir(F-C)*abs(F-B)+F;

  pair t(pair X) { return A + (X-A) * (F-A) / (B-A); }

  pair D = t(C);

  filldraw(A--F--B--cycle, opacity(0.1)+red, gray);
  filldraw(A--C--D--cycle, opacity(0.1)+orange, gray);
  filldraw(F--B--C--cycle, opacity(0.1)+lightcyan, gray);

  draw(circumcircle(A, B, D), orange+dashed);
  draw(circumcircle(B, C, F), orange+dashed);
  draw(B--D, gray);
  draw(F--D, gray);
  draw(A--B--D--cycle, black+0.8);

  dot("$F$", F, dir(115));
  dot("$C$", C, dir(C));
  dot("$B$", B, dir(B));
  dot("$M$", M, dir(280));
  dot("$A$", A, dir(A));
  dot("$D$", D, dir(60));

  /* TSQ Source:

  F = dir 157 R115
  C = -F
  B = conj(F)
  M = origin R280
  A = dir(F-C)*abs(F-B)+F

  !pair t(pair X) { return A + (X-A) * (F-A) / (B-A); }

  D = t(C) R60

  A--F--B--cycle 0.1 red / gray
  A--C--D--cycle 0.1 orange / gray
  F--B--C--cycle 0.1 lightcyan / gray

  circumcircle A B D orange dashed
  circumcircle B C F orange dashed
  B--D gray
  F--D gray
  A--B--D--cycle black+0.8

  */
  \end{asy}
