\begin{asy}
    pair A = 2*dir(0);
    pair B = dir(180);
    pair H = B+4*A;
    pair X = (2+63**0.5,1);
    pair Y = (2+63**0.5,-1);

    draw(B--H, blue);
    draw(A--X, red, EndArrow(TeXHead), Margins);
    draw(A--Y, red, EndArrow(TeXHead), Margins);
    pair M = midpoint(X--Y);
    draw(H--M, dotted);
    draw(X--Y, dotted);
    draw(X--H--Y, dashed+heavygreen);

    dot("$A$", A, dir(270));
    label("rabbit", A, dir(90));
    dot("$B$", B, dir(270));
    label("hunter", B, dir(90));
    dot("$H$", H, dir(270));
    dot("$X$", X, dir(X));
    dot("$Y$", Y, dir(Y));
    dot("$M$", M, dir(M));
    label("$n$", A--X, dir(90), red);
    label("$n$", A--Y, dir(-90), red);

    /* TSQ Source:

    A = 2*dir(0) R270
    B = dir(180) R270
    H = B+4*A R270
    X = (2+63**0.5,1)
    Y = (2+63**0.5,-1)

    B--H blue
    X--A--Y red
    M = midpoint X--Y
    H--M dotted
    X--Y dotted
    X--H--Y dashed heavygreen

    */
  \end{asy}
