\begin{asy}
pair A = dir(110);
pair B = dir(230);
pair C = dir(310);
pair U = dir(250);
pair U_1 = A*B/U;
pair U_2 = A*C/U;
pair T = extension(B, U_1, C, U_2);
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
filldraw(A--B--C--cycle, opacity(0.1)+lightred, red);
draw(A--U, deepgreen);
draw(C--U_2, deepgreen);
draw(B--U_1, deepgreen);
draw(B--U_2, red);
draw(U_1--U--U_2, red);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$U$", U, dir(U));
dot("$U_1$", U_1, dir(U_1));
dot("$U_2$", U_2, dir(U_2));
dot("$T$", T, dir(T));

/* TSQ Source:

A = dir 110
B = dir 230
C = dir 310
U = dir 250
U_1 = A*B/U
U_2 = A*C/U
T = extension B U_1 C U_2
unitcircle 0.1 lightcyan / blue
A--B--C--cycle 0.1 lightred / red
A--U deepgreen
C--U_2 deepgreen
B--U_1 deepgreen

*/
\end{asy}
