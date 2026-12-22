\begin{asy}
pair I = origin;
pair D = dir(110);
pair E = dir(210);
pair F = dir(330);
draw(D--E--F--cycle, blue);
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
pair A = 2*E*F/(E+F);
pair B = 2*F*D/(F+D);
pair C = 2*D*E/(D+E);
draw(A--B--C--cycle, blue);
pair R = -E*F/D;
pair P = -R+2*(projection(R, A)*I);
filldraw(circumcircle(P, C, E), opacity(0.1)+lightcyan, deepgreen);
filldraw(circumcircle(P, B, F), opacity(0.1)+lightcyan, deepgreen);
pair Q = reflect(circumcenter(C, P, E), circumcenter(B, P, F))*P;
pair T = extension(P, Q, D, I);
draw(A--T, deepcyan);
draw(D--T--P, deepcyan);
draw(D--R, lightblue);
draw(A--P, lightblue);

dot("$I$", I, dir(45));
dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$R$", R, dir(R));
dot("$P$", P, dir(200));
dot("$Q$", Q, dir(70));
dot("$T$", T, dir(T));

/* TSQ Source:

I = origin R45
D = dir 110
E = dir 210
F = dir 330
D--E--F--cycle blue
unitcircle 0.1 lightcyan / blue
A = 2*E*F/(E+F)
B = 2*F*D/(F+D)
C = 2*D*E/(D+E)
A--B--C--cycle blue
R = -E*F/D
P = -R+2*foot I A R R200
circumcircle P C E 0.1 lightcyan / deepgreen
circumcircle P B F 0.1 lightcyan / deepgreen
Q = -P+2*foot P circumcenter C P E circumcenter B P F R70
T = extension P Q D I
A--T deepcyan
D--T--P deepcyan
D--R lightblue
A--P lightblue

*/
\end{asy}
