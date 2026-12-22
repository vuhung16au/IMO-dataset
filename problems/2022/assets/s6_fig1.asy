\begin{asy}
  size(11cm);
  defaultpen(fontsize(8pt));
  filldraw(box( (0,0),(15,-15) ), black, black+2);
  int L = 0;
  void go(int x, int y) {
    ++L;
    filldraw(shift(x,-y-1)*unitsquare, paleyellow,black);
    label("$"+(string)L+"$", (x+0.5,-y-0.5));
  }
  for (int m=0; m<=2; ++m) {
    go(6*m, 0);
    go(6*m+1, 0);
    go(6*m+2, 0);
    for (int j=0; j<7; ++j) {
      go(6*m+1, 2*j+1);
      go(6*m+1, 2*j+2);
      go(6*m, 2*j+2);
      go(6*m+2, 2*j+2);
    }

    if (m != 2) {
      go(6*m+3, 0);
      go(6*m+3, 1);
      go(6*m+4, 1);
      go(6*m+5, 1);
      go(6*m+5, 0);
      for (int j=1; j<7; ++j) {
        go(6*m+4, 2*j);
        go(6*m+4, 2*j+1);
        go(6*m+3, 2*j+1);
        go(6*m+5, 2*j+1);
      }
      go(6*m+4,14);
    }
  }
\end{asy}
