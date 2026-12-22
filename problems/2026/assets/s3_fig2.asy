\begin{asy}
    size(12cm);
    dotfactor *= 2;
    draw((0,0)--(15,0));
    dot((0,0));
    dot((1,0));
    dot((3,0));
    dot((7,0));
    dot((15,0));
    void draw_cut(pair P) {
      real e = 0.2;
      draw((P+(e,e))--(P-(e,e)), red);
      draw((P+(-e,e))--(P-(-e,e)), red);
    }
    draw_cut((2.6,0));
    draw_cut((5.9,0));
    draw_cut((11,0));
    label("$\boxed{a_1=1}$", (0.2,1), dir(90), blue);
    label("$\boxed{a_2=2}$", (2,1), dir(90), blue);
    label("$\boxed{a_3=4}$", (5,1), dir(90), blue);
    label("$\boxed{a_4=8}$", (11,1), dir(90), blue);

    pair P1 = (9, -0.5);
    pair P2 = (13, -0.5);
    pair P3 = (4.45, -0.5);
    pair P4 = (1.8, -0.5);
    pair P5 = (6.45, -0.5);
    pair P6 = (0.5, -0.5);
    pair P7 = (2.8, -0.5);

    label("$4$", P1 + dir(90), purple);
    label("$4$", P2 + dir(90), purple);
    label("$2.9$", P3 + dir(90), purple);
    label("$1.6$", P4 + dir(90), purple);
    label("$1.1$", P5 + dir(90), purple);
    label("$1$", P6 + dir(90), purple);
    label("$0.4$", P7 + dir(90), purple);

    void draw_arc(string s, pair P, pair Q) {
      pair M = (P+Q)/2+dir(-90)*abs(P-Q)/4;
      draw(P..M..Q, red, Margins);
      label(s, M, dir(-90), red);
    }
    draw_arc("$d_1$", P1, P2);
    draw_arc("$d_2$", P3, P4);
    draw_arc("$d_3$", P5, P6);

    label("$x_1$", P1, purple);
    label("$x_2$", P2, purple);
    label("$x_3$", P3, purple);
    label("$x_4$", P4, purple);
    label("$x_5$", P5, purple);
    label("$x_6$", P6, purple);
    label("$x_7$", P7, purple);

    pair v8 = (13,-4);
    pair v4 = (9,-4);
    pair v2 = (7,-6);
    pair v1 = (11,-6);
    pair v0 = (7,-8);
    draw("$d_1$", circle(v8-(0.7,0), 0.7), red);
    draw("$d_2$", v4--v2, red);
    draw("$d_3$", v1--v4, red);
    draw("$d_4=x_7$", v2--v0, red);
    real r = 0.4;

    label("$\Gamma$", (2,-6), deepgreen+fontsize(24pt));

    filldraw(circle(v8, r), palegreen, deepgreen);
    filldraw(circle(v4, r), palegreen, deepgreen);
    filldraw(circle(v2, r), palegreen, deepgreen);
    filldraw(circle(v1, r), palegreen, deepgreen);
    filldraw(circle(v0, r), palegreen, dotted);

    label("$8$", v8, fontsize(12pt));
    label("$4$", v4, fontsize(12pt));
    label("$2$", v2, fontsize(12pt));
    label("$1$", v1, fontsize(12pt));
    label("$0$", v0, fontsize(12pt));

    label("$2.9$", v4+r*dir(180), dir(180), purple);
    label("$1.1$", v4+r*dir(0), dir(0), purple);
    label("$1$", v1+r*dir(90), dir(90), purple);
    label("$1.6$", v2+r*dir(90), dir(90), purple);
    label("$0.4$", v2+r*dir(180), dir(180), purple);
    label("$4$", v8+r*dir(100), dir(100), purple);
    label("$4$", v8+r*dir(260), dir(260), purple);
    label("dummy", v0, dir(-90));
  \end{asy}
