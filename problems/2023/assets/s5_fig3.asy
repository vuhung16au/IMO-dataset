\begin{asy}
  size(11cm);
  pair X = dir(240); pair Y = dir(0);
  path c = scale(0.3)*unitcircle;
  int[] t = {0,0,2,2,3,0};
  for (int i=0; i<5; ++i) {
    for (int j=0; j<=i; ++j) {
      if (j <= t[i]) {
        draw((i*X+j*Y)--((i+1)*X+j*Y), blue+1.4);
      }
      if (j >= t[i]) {
        draw((i*X+j*Y)--((i+1)*X+(j+1)*Y), blue+1.4);
      }
    }
  }
  for (int i=0; i<=5; ++i) {
    for (int j=0; j<=i; ++j) {
      filldraw(shift(i*X+j*Y)*c, (t[i]==j) ? lightred : white, black);
    }
  }
  label("$T_1$", 6*X+3*Y, fontsize(14pt));

  transform sh = shift(7,0);
  draw(sh*((5*X+0*Y)--(0*X+0*Y)--(2*X+2*Y)--(3*X+2*Y)--(4*X+3*Y)), blue+1.4);
  for (int i=0; i<=5; ++i) {
    filldraw(sh*shift(i*X+t[i]*Y)*c, lightred, black);
  }
  label("$T_2$", sh*(6*X+3*Y), fontsize(14pt));
  \end{asy}
