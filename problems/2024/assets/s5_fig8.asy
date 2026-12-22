\begin{asy}
    usepackage("amssymb");
    unitsize(0.7cm);
    pen gr = gray+linetype("4 2");
    void setup(int n) {
      for (int i=0; i<=n-1; ++i) {
        draw((0,i)--(n,i), gr);
      }
      for (int i=0; i<=n; ++i) {
        draw((i,0)--(i,n-1), gr);
      }
      draw(box((0,-1), (n,0)), black);
      draw(box((0,n-1), (n,n)), black);
      draw(box((0,-1), (n,n)), black);
      label((n/2,n-0.5), "Starting row");
      label((n/2,-0.5), "Goal row");

      path p = (0,n);
      for (int i=0; i<n/2; ++i) {
        p = p--(i,n-1-i)--(i+1,n-1-i);
      }
      for (int i=(n+1)#2; i<n; ++i) {
        p = p--(i,i)--(i+1,i);
      }
      p = p--(n,n)--cycle;
      filldraw(p, opacity(0.15)+yellow, blue+1.8);
    }
    setup(13);
    label((0.5,11.5), "($M$)", red+fontsize(9pt));
    label((1.5,10.5), "($M$)", red+fontsize(9pt));
    label((2.5,9.5), "($M$)", red+fontsize(9pt));
    label((3.5,8.5), "$M_1$", red);
    label((4.5,7.5), "X", brown);
    label((11.5,1.5), "$M_2$", red);
    for (int i=1; i<=6; ++i) {
      label((11.5-i,1.5+i), "$\clubsuit$", deepgreen);
    }
  \end{asy}
