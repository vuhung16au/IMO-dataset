\begin{asy}
    pair A = (0,5);
    pair C = (3,0);
    pair B = -C;
    pair D = origin;
    pair I = incenter(A,B,C);
    pair E = extension(B,I,A,C);
    pair K = incenter(A,D,C);
    draw(A--D--C--cycle);
    draw(C--I--E--K);
    draw(D--K);

    dot("$A$", A, dir(90));
    dot("$C$", C, dir(-45));
    dot("$D$", D, dir(-90));
    dot("$I$", I, dir(180));
    dot("$E$", E, dir(45));
    dot("$K$", K, 1.3*dir(-90));

    label("$2x$", A, dir(K-A)*8);
    label(rotate(-35)*"$45^{\circ}-x$", C+dir(130)*1.2);
    label(rotate(-10)*"$45^{\circ}-x$", C+dir(155));
    label("$45^{\circ}$", E, dir(240)*6);
    label("$3x$", E, dir(-80)*6);
    markangle(9.0,D,I,C);
    markangle(9.0,E,I,A);
  \end{asy}
