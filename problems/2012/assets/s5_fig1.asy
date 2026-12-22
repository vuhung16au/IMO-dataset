\begin{asy}
    size(10cm);
    pair A = dir(180);
    pair B = dir(0);
    pair C = dir(140);
    pair D = (C.x,0);
    pair X = 0.55*C+0.45*D;
    pair K = plain.intersectionpoint(A--X, circle(B, abs(C-B)));
    pair L = plain.intersectionpoint(B--X, circle(A, abs(C-A)));
    pair K1= -K+2*(projection(K, A)*B);
    pair L1= -L+2*(projection(L, B)*A);
    pair M = extension(A,L,B,K);

    draw(A--B--C--cycle);
    draw(A--K1);
    draw(B--L1);
    draw(circumcircle(K,L,K1), dashed);
    draw(circle(B, abs(C-B)));
    draw(circle(A, abs(C-A)));

    draw(A--L, dotted);
    draw(B--K, dotted);

    clip((1.2,-0.4)--(1.2,2.3)--(-2.4,2.3)--(-2.4,-0.4)--cycle);

    dot("$A$", A, dir(225));
    dot("$B$", B, dir(-45));
    dot("$C$", C, 1.2*dir(110));
    dot("$D$", D, dir(-90));
    dot("$X$", X, dir(-80));
    dot("$K$", K, dir(-50));
    dot("$L$", L, dir(240));
    dot("$K^\ast$", K1, dir(60));
    dot("$L^\ast$", L1, dir(L-B));
    dot("$M$", M, dir(270));
  \end{asy}
