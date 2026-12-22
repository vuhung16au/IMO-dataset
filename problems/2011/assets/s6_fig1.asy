\begin{asy}
    size(11cm);
    pair A = dir(110);
    dot("$A$", A, dir(A));
    pair B = dir(195);
    dot("$B$", B, dir(160));
    pair C = dir(325);
    dot("$C$", C, 1.4*dir(30));
    pair P = dir(270);
    dot("$P$", P, dir(P));
    draw(unitcircle);
    draw(A--B--C--cycle);

    pair U = P+(2,0);
    pair V = 2*P-U;

    pair X_1 = reflect(B,C)*P;
    pair Y_1 = reflect(C,A)*P;
    pair Z_1 = reflect(A,B)*P;
    pair X_2 = extension(B, C, U, V);
    dot(X_2);
    pair Y_2 = extension(C, A, U, V);
    dot(Y_2);
    pair Z_2 = extension(A, B, U, V);
    dot(Z_2);
    draw(B--Z_2, dotted);
    draw(C--Y_2, dotted);
    draw(C--X_2, dotted);
    draw(X_2--Z_2);

    pair A_1 = extension(Y_1, Y_2, Z_1, Z_2);
    dot("$A_1$", A_1, dir(A_1));
    pair B_1 = extension(Z_1, Z_2, X_1, X_2);
    dot("$B_1$", B_1, dir(B_1));
    pair C_1 = extension(X_1, X_2, Y_1, Y_2);
    dot("$C_1$", C_1, dir(50));

    draw(A_1--B_1--C_1--cycle, black+1);
    draw(C_1--X_2, dotted);
    pair O_1 = circumcenter(A_1, B_1, C_1);
    draw(arc(O_1, abs(O_1-A_1), -80, 140));

    pair A_2 = A*A/P;
    dot("$A_2$", A_2, dir(-20));
    pair B_2 = B*B/P;
    dot("$B_2$", B_2, dir(130));
    pair C_2 = C*C/P;
    dot("$C_2$", C_2, dir(C_2));
    draw(A_2--B_2--C_2--cycle, black+1);

    pair T = extension(A_1, A_2, B_1, B_2);
    dot("$T$", T, dir(T));
    draw(T--A_1, dashed);
    draw(T--B_1, dashed);
    draw(T--C_1, dashed);

    /*
    A = dir 110
    B = dir 195
    C = dir 325
    P = dir 270

    unitcircle
    A--B--C--cycle blue
    U := P+(2,0)
    V := 2*P-U
    X = reflect(B,C)*P
    Y = reflect(C,A)*P
    Z = reflect(A,B)*P
    Y--Z heavygreen

    X1 := extension B C U V
    Y1 := extension C A U V
    Z1 := extension A B U V

    A_1 = extension Y Y1 Z Z1
    B_1 = extension Z Z1 X X1
    C_1 = extension X X1 Y Y1
    A_1--B_1--C_1--cycle red
    circumcircle A_1 B_1 C_1

    circumcircle B Z X dotted
    circumcircle C X Y dotted
    circumcircle A Y Z dotted

    M = extension A_1 A*A/P B_1 B*B/P
    */
  \end{asy}
