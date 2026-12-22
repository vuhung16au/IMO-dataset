\begin{asy}
  unitsize(0.65cm);
  int n = 3;
  int N = n*n;
  path outer = box((0,0),(N,N));
  pair P(int i, int j) {
    return (n*i+j,n*j-i+n-1);
  }
  pair Q(int i, int j) {
    return P(i,j)+(0.5,0.5);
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
  draw((0,0)--Q(0,0)--Q(0,1)--Q(2,2)--(N,N), deepgreen+1.5);
  draw((0,N)--Q(0,2)--Q(1,1)--Q(2,1)--(N,0), deepgreen+1.5);
  real r = 0.4;
  filldraw(circle(Q(0,0), r), lightgreen, deepgreen+1.5);
  filldraw(circle(Q(0,1), r), lightgreen, deepgreen+1.5);
  filldraw(circle(Q(2,2), r), lightgreen, deepgreen+1.5);
  filldraw(circle(Q(0,2), r), lightgreen, deepgreen+1.5);
  filldraw(circle(Q(1,1), r), lightgreen, deepgreen+1.5);
  filldraw(circle(Q(2,1), r), lightgreen, deepgreen+1.5);

  label("$\mathbf{N}$", (2.5,9.5));
  label("$\mathbf{N}$", (5.5,8.5));
  label("$\mathbf{N}$", (8.5,7.5));

  label("$\mathbf{W}$", (1.5,8.5));
  label("$\mathbf{W}$", (0.5,5.5));
  label("$\mathbf{W}$", (-0.5,2.5));

  label("$\mathbf{E}$", (9.5,6.5));
  label("$\mathbf{E}$", (8.5,3.5));
  label("$\mathbf{E}$", (5.5,4.5));

  label("$\mathbf{S}$", (7.5,2.5));
  label("$\mathbf{S}$", (1.5,4.5));
  label("$\mathbf{S}$", (0.5,1.5));
  label("$\mathbf{S}$", (3.5,0.5));
  label("$\mathbf{S}$", (4.5,3.5));
  label("$\mathbf{S}$", (6.5,-0.5));
\end{asy}
