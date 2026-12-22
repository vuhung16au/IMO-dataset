\begin{asy}
  dotfactor *= 2;
  unitsize(2cm);
  pair A = dir(90);
  pair B = dir(210);
  pair C = dir(330);
  pair X = midpoint(B--C);
  pair Y = midpoint(C--A);
  pair Z = midpoint(A--B);
  picture tri;
  dot(tri, A);
  dot(tri, B);
  dot(tri, C);
  dot(tri, X);
  dot(tri, Y);
  dot(tri, Z);
  picture left_case;
  picture right_case;
  add(left_case, tri);
  add(right_case, tri);

  draw(left_case, (1.2*A-0.2*B)--(1.2*B-0.2*A), red, Arrows);
  draw(left_case, circle((C+X+Y)/3, 0.75), blue);
  label(left_case, "Long line present", 1.2*dir(-90));

  draw(right_case, (1.3*A-0.3*X)--(1.3*X-0.3*A), deepgreen, Arrows);
  draw(right_case, (1.3*B-0.3*Y)--(1.3*Y-0.3*B), deepgreen, Arrows);
  draw(right_case, (1.3*C-0.3*Z)--(1.3*Z-0.3*C), deepgreen, Arrows);

  label(right_case, "No long line", 1.2*dir(-90));

  add(left_case);
  add(shift(3,0)*right_case);
\end{asy}
