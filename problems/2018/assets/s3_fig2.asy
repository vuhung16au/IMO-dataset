\begin{asy}
  size(8cm);
  pair P(int x, int y) {
    return x*dir(60)+y*dir(0);
  }
  pair A = P(12,0);
  draw(A--P(0,0)--P(0,12)--cycle, gray+0.4);
  draw(A--P(11,1)--P(9,1)--P(8,2)--P(5,5)--P(3,7)--P(1,7)--P(0,8),
    orange+1.1, EndArrow(TeXHead));
  draw(P(0,7)--P(7,0), blue);
  draw(P(0,9)--P(3,9), blue);
  draw(P(7,0)--P(6,0)--P(5,1)--P(3,1)--P(2,2)--P(0,2),
    orange+1.1, EndArrow(TeXHead));

  dot("$A$", A, dir(90));
  dot("$B$", P(0,8), dir(-90));
  dot("$C$", P(7,0), dir(150));
  dot("$D$", P(0,2), dir(-90));
  dot("$X$", P(0,7), dir(-90));
  dot("$Y$", P(0,9), dir(-90));
  dot(P(3,9));
\end{asy}
