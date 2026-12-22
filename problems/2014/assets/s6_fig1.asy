\begin{asy}
  size(2cm);
  pair A = dir(  0); dot(A);
  pair B = dir( 72); dot(B);
  pair C = dir(144); dot(C);
  pair D = dir(216); dot(D);
  pair E = dir(288); dot(E);
  draw(D--E--A--B--C, blue);
  draw(C--D, red);
  label("$\ell$", 0.5*C+0.5*D, dir(180));
  label("$v$", E, dir(E));
 \end{asy}
