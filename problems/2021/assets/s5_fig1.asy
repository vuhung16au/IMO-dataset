\begin{asy}
  size(14cm);
  dotfactor *= 1.5;
  picture base;
  picture pA, pB, pC, pD, pE, pF, pG;
  pen old = black;
  pen used = mediumred;
  pen active = red;

  draw(pA, unitcircle);
  label(pA, "Initial", origin);
  dot(pA, "$1$", dir(  0), dir(  0), old);
  dot(pA, "$4$", dir( 60), dir( 60), old);
  dot(pA, "$2$", dir(120), dir(120), old);
  dot(pA, "$5$", dir(180), dir(180), old);
  dot(pA, "$3$", dir(240), dir(240), old);
  dot(pA, "$6$", dir(300), dir(300), old);

  draw(pB, unitcircle);
  dot(pB, "$\boxed{1}$", dir(  0), dir(  0), active);
  dot(pB, "$6$", dir( 60), dir( 60), old);
  dot(pB, "$2$", dir(120), dir(120), old);
  dot(pB, "$5$", dir(180), dir(180), old);
  dot(pB, "$3$", dir(240), dir(240), old);
  dot(pB, "$4$", dir(300), dir(300), old);
  draw(pB, dir(60)--dir(300), blue+dotted, Arrows(TeXHead), Margins);

  draw(pC, unitcircle);
  dot(pC, "$1$", dir(  0), dir(  0), used);
  dot(pC, "$5$", dir( 60), dir( 60), old);
  dot(pC, "$\boxed{2}$", dir(120), dir(120), active);
  dot(pC, "$6$", dir(180), dir(180), old);
  dot(pC, "$3$", dir(240), dir(240), old);
  dot(pC, "$4$", dir(300), dir(300), old);
  draw(pC, dir(60)--dir(180), blue+dotted, Arrows(TeXHead), Margins);

  draw(pD, unitcircle);
  dot(pD, "$1$", dir(  0), dir(  0), used);
  dot(pD, "$5$", dir( 60), dir( 60), old);
  dot(pD, "$2$", dir(120), dir(120), used);
  dot(pD, "$4$", dir(180), dir(180), old);
  dot(pD, "$\boxed{3}$", dir(240), dir(240), active);
  dot(pD, "$6$", dir(300), dir(300), old);
  draw(pD, dir(180)--dir(300), blue+dotted, Arrows(TeXHead), Margins);

  draw(pE, unitcircle);
  dot(pE, "$1$", dir(  0), dir(  0), used);
  dot(pE, "$5$", dir( 60), dir( 60), old);
  dot(pE, "$3$", dir(120), dir(120), used);
  dot(pE, "$\boxed{4}$", dir(180), dir(180), active);
  dot(pE, "$2$", dir(240), dir(240), used);
  dot(pE, "$6$", dir(300), dir(300), old);
  draw(pE, dir(120)--dir(240), blue+dotted, Arrows(TeXHead), Margins);

  draw(pF, unitcircle);
  dot(pF, "$1$", dir(  0), dir(  0), used);
  dot(pF, "$\boxed{5}$", dir( 60), dir( 60), active);
  dot(pF, "$3$", dir(120), dir(120), used);
  dot(pF, "$4$", dir(180), dir(180), used);
  dot(pF, "$2$", dir(240), dir(240), used);
  dot(pF, "$6$", dir(300), dir(300), old);
  draw(pF, dir(120)--dir(0), blue+dotted, Arrows(TeXHead), Margins);

  draw(pG, unitcircle);
  dot(pG, "$1$", dir(  0), dir(  0), used);
  dot(pG, "$5$", dir( 60), dir( 60), used);
  dot(pG, "$3$", dir(120), dir(120), used);
  dot(pG, "$4$", dir(180), dir(180), used);
  dot(pG, "$2$", dir(240), dir(240), used);
  dot(pG, "$\boxed{6}$", dir(300), dir(300), active);
  draw(pG, dir(0)--dir(240), blue+dotted, Arrows(TeXHead), Margins);

  add(shift(-3,3)*pA);
  add(shift(0,3)*pB);
  add(shift(3,3)*pC);
  add(shift(6,3)*pD);
  add(shift(0,0)*pE);
  add(shift(3,0)*pF);
  add(shift(6,0)*pG);
\end{asy}
