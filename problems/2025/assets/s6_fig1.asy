\begin{asy}
  unitsize(0.4cm);
  int n = 5;
  int N = n*n;
  path outer = box((0,0),(N,N));
  pair P(int i, int j) {
    return (n*i+j,n*j-i+n-1);
  }
  for (int i=0; i<N; ++i) {
    draw((0,i)--(N,i), dotted);
    draw((i,0)--(i,N), dotted);
  }
  for (int i=-n; i<2*n; ++i) {
  for (int j=-n; j<2*n; ++j) {
    fill(shift(P(i,j))*unitsquare);
    filldraw(shift(P(i,j)+(1,0))*scale(n)*unitsquare, opacity(0.2)+yellow, red+1.2);
  }
  }
  clip(outer);
  draw(outer, blue+1.8);
\end{asy}
