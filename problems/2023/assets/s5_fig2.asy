\begin{asy}
  size(8cm);
  pair X = dir(240); pair Y = dir(0);
  path c = scale(0.5)*unitcircle;

  fill(shift(0*X+0*Y)*c, heavyred);

  fill(shift(1*X+0*Y)*c, red);
  fill(shift(2*X+2*Y)*c, red);

  fill(shift(3*X+0*Y)*c, magenta);
  fill(shift(4*X+2*Y)*c, magenta);
  fill(shift(5*X+4*Y)*c, magenta);
  fill(shift(6*X+6*Y)*c, magenta);

  fill(shift(7*X+0*Y)*c,   lightred);
  fill(shift(8*X+2*Y)*c,   lightred);
  fill(shift(9*X+4*Y)*c,   lightred);
  fill(shift(10*X+6*Y)*c,  lightred);
  fill(shift(11*X+8*Y)*c,  lightred);
  fill(shift(12*X+10*Y)*c, lightred);
  fill(shift(13*X+12*Y)*c, lightred);
  fill(shift(14*X+14*Y)*c, lightred);

  for (int i=0; i<15; ++i) {
    for (int j=0; j<=i; ++j) {
      draw(shift(i*X+j*Y)*c);
    }
  }
  \end{asy}
