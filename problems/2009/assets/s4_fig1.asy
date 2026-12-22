\begin{asy}
    size(7cm);
    pair A = (0,7);
    pair C = (3,0);
    pair B = -C;
    pair I = incenter(A,B,C);
    pair D = origin;
    pair E = extension(B,I,A,C);
    pair K = incenter(A,D,C);
    draw(A--B--C--cycle);
    draw(A--D--K);
    draw(B--E--K);
    draw(incircle(A,D,C));
    markangle(9.0,B,E,K);
    dot("$A$", A, dir(90));
    dot("$C$", C, dir(-45));
    dot("$B$", B, dir(225));
    dot("$D$", D, dir(-90));
    dot("$E$", E, dir(45));
    dot("$K$", K, dir(-30));
  \end{asy}
