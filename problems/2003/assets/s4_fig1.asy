\begin{asy}
pair B = dir(150);
pair A = dir(200);
pair C = dir(340);
pair D = plain.intersectionpoints(2*A*C/(A+C)--B, unitcircle)[0];

draw(A--D--C--B--A--C, lightblue);
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
pair P = projection(B, C)*D;
pair Q = projection(A, C)*D;
pair R = projection(A, B)*D;
draw(P--D--R, blue);
draw(R--A, lightblue);

draw(P--R, red);
pair O = origin;
pair E = -D+2*(projection(D, Q)*O);
pair F = -B+2*(projection(B, Q)*O);

draw(B--E, red);
draw(B--F, lightblue);
draw(D--E, lightblue);

dot("$B$", B, dir(B));
dot("$A$", A, dir(A));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$P$", P, dir(60));
dot("$Q$", Q, dir(315));
dot("$R$", R, dir(R));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));

/* TSQ Source:

B = dir 150
A = dir 200
C = dir 340
D = IP 2*A*C/(A+C)--B unitcircle

A--D--C--B--A--C lightblue
unitcircle 0.1 lightcyan / blue
P = foot D B C R60
Q = foot D A C R315
R = foot D A B
P--D--R blue
R--A lightblue

P--R red
O := origin
E = -D+2*foot O D Q
F = -B+2*foot O B Q

B--E red
B--F lightblue
D--E lightblue

*/
\end{asy}
