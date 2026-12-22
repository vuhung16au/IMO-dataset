\begin{asy}
  draw(unitcircle);
  pair P_1 = dir(100);
  pair P_2 = dir(150);
  pair P_3 = dir(190);
  pair P_4 = dir(210);
  pair P_5 = dir(280);
  pair P_6 = dir(340);
  pair P_7 = dir(2);
  pair P_8 = dir(55);
  dot("$1$", P_1, dir(P_1));
  dot("$2$", P_2, dir(P_2));
  dot("$3$", P_3, dir(P_3));
  dot("$4$", P_4, dir(P_4));
  dot("$5$", P_5, dir(P_5));
  dot("$6$", P_6, dir(P_6));
  dot("$7$", P_7, dir(P_7));
  dot("$8$", P_8, dir(P_8));
  draw(P_1--P_5);
  draw(P_2--P_6);
  draw(P_3--P_7);
  draw(P_4--P_8);
  dot(extension(P_1, P_5, P_2, P_6), red);
  dot(extension(P_1, P_5, P_3, P_7), red);
  dot(extension(P_1, P_5, P_4, P_8), red);
  dot(extension(P_2, P_6, P_3, P_7), red);
  dot(extension(P_2, P_6, P_4, P_8), red);
  dot(extension(P_3, P_7, P_4, P_8), red);
\end{asy}
