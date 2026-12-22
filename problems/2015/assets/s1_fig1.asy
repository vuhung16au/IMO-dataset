\begin{asy}
  size(4cm);
  draw(unitcircle);
  dotfactor *= 1.5;
  pair O = (0,0);
  dot("$O$", O, dir(-90), blue);
  pair A = dir(37);
  pair B = A*dir(-60);
  pair C = B*dir(-60);
  pair X = dir(117);
  pair Y = X*dir(60);
  draw(O--X--Y--cycle, deepgreen+dashed);
  dot(X, deepgreen);
  dot(Y, deepgreen);
  draw(B--O--A--B--C--O, red+dashed);
  dot(A, red);
  dot(B, red);
  dot(C, red);
\end{asy}
