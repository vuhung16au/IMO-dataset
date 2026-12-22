\begin{asy}
pair A_1 = origin;
pair A_2 = A_1+dir(0);
pair B_1 = A_2+dir(37);
pair B_2 = B_1+dir(120);
pair C_1 = B_2+dir(157);
pair C_2 = C_1+dir(240);

pair A = extension(B_1, B_2, C_1, C_2);
pair B = extension(C_1, C_2, A_1, A_2);
pair C = extension(A_1, A_2, B_1, B_2);

filldraw(A--B--C--cycle, opacity(0.1)+lightcyan, lightblue);

draw(A_1--A_2, red+1, EndArrow(TeXHead), Margins);
draw(B_1--B_2, red+1, EndArrow(TeXHead), Margins);
draw(C_1--C_2, red+1, EndArrow(TeXHead), Margins);
draw(A_2--B_1, blue+1, EndArrow(TeXHead), Margins);
draw(B_2--C_1, blue+1, EndArrow(TeXHead), Margins);
draw(C_2--A_1, blue+1, EndArrow(TeXHead), Margins);

filldraw(A_1--B_1--C_1--cycle, opacity(0.1)+lightgreen, heavygreen);
draw(A_1--B_2, dotted+heavycyan);
draw(B_1--C_2, dotted+heavycyan);
draw(C_1--A_2, dotted+heavycyan);

dot("$A_1$", A_1, dir(270));
dot("$A_2$", A_2, dir(270));
dot("$B_1$", B_1, dir(30));
dot("$B_2$", B_2, dir(30));
dot("$C_1$", C_1, dir(150));
dot("$C_2$", C_2, dir(150));
dot("$A$", A, dir(90));
dot("$B$", B, dir(210));
dot("$C$", C, dir(330));

/* TSQ Source:

A_1 = origin R270
A_2 = A_1+dir(0) R270
B_1 = A_2+dir(37) R30
B_2 = B_1+dir(120) R30
C_1 = B_2+dir(157) R150
C_2 = C_1+dir(240) R150

A = extension B_1 B_2 C_1 C_2 R90
B = extension C_1 C_2 A_1 A_2 R210
C = extension A_1 A_2 B_1 B_2 R330

A--B--C--cycle 0.1 lightcyan / lightblue

!draw(A_1--A_2, red+1, EndArrow(TeXHead), Margins);
!draw(B_1--B_2, red+1, EndArrow(TeXHead), Margins);
!draw(C_1--C_2, red+1, EndArrow(TeXHead), Margins);
!draw(A_2--B_1, blue+1, EndArrow(TeXHead), Margins);
!draw(B_2--C_1, blue+1, EndArrow(TeXHead), Margins);
!draw(C_2--A_1, blue+1, EndArrow(TeXHead), Margins);

A_1--B_1--C_1--cycle 0.1 lightgreen / heavygreen
A_1--B_2 dotted heavycyan
B_1--C_2 dotted heavycyan
C_1--A_2 dotted heavycyan

*/
\end{asy}
