\begin{asy}
    size(12cm);
    picture pic;
    pair A = dir(110);
    pair B = dir(160);
    pair C = dir(20);
    pair D = midpoint(B--C);
    filldraw(pic, A--C--D--cycle, opacity(0.2)+cyan, blue);
    filldraw(pic, A--B--D--cycle, opacity(0.2)+red, blue);
    dot(pic, "$A$", A, dir(90));
    dot(pic, "$B$", B, dir(-90));
    dot(pic, "$C$", C, dir(-90));
    dot(pic, "$D$", D, dir(-90));
    transform t = shift(2.5,0);
    add(pic);
    add(t*pic);
    markangle(n=2, radius=15.0, A,D,B,black);
    markangle(n=2, radius=15.0, t*B,t*A,t*D,black);
  \end{asy}
