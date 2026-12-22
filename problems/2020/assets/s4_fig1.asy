\begin{asy}
  pair P(int i, int j) { return (i+j/10, j+i/10); }
  dotfactor *= 2;
  for (int i=0; i<4; ++i) {
  for (int j=0; j<4; ++j) {
    dot( P(i,j) );
    if (j!=0) {
      draw(P(i,j-1)--P(i,j), red, EndArrow, Margin(4,4));
    }
    if (i != 0) {
      draw(P(i-1,j)--P(i,j), blue, EndArrow, Margin(4,4));
    }
  }
  }
\end{asy}
