\begin{asy}
    void draw_cut(pair P, pen p) {
      real e = 0.2;
      draw((P+(e,e))--(P-(e,e)), p);
      draw((P+(-e,e))--(P-(-e,e)), p);
    }
    dotfactor *= 2;
    draw((0,3)--(12,3));
    draw((0,2)--(8,2));
    draw((0,1)--(5,1));
    draw((0,0)--(7,0));
    dot((0,3));
    dot((5,3));
    dot((10,3));
    dot((12,3));
    dot((0,2));
    dot((1,2));
    dot((3,2));
    dot((8,2));
    dot((0,1));
    dot((5,1));
    dot((0,0));
    dot((7,0));
    label("$S$", (-1,3), dir(180));
    label("$T$", (-1,2), dir(180));
    label("Leftover", (-1,1), dir(180));
    label("Leftover", (-1,0), dir(180));
    draw((1,2)--(1,3), gray, Margins);
    draw((3,2)--(3,3), gray, Margins);
    draw((5,2)--(5,3), gray, Margins);
    draw((8,2)--(8,3), deepgreen+dotted, Margins);
    draw_cut((1,3), black);
    draw_cut((3,3), black);
    draw_cut((8,3), black);
    draw_cut((5,2), black);
    draw_cut((11,3), red);
    draw_cut((2.5,1), red);
    draw_cut((3.5,0), red);
    draw((8,3.4)--(8,3.6)--(12,3.6)--(12,3.4), blue);
    label("$\Sigma(S)-\Sigma(T)$", (10,3.6), dir(90), blue);
    draw((8,1.6)--(8,1.4)--(10,1.4)--(10,1.6), blue);
    label("$G$", (9,1.4), dir(-90), blue);
  \end{asy}
