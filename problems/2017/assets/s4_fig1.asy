\begin{asy}
size(10cm);
pair T = dir(100);
pair S = dir(165);
pair R = 2*S-T;
pair E = dir(0);
pair A = plain.intersectionpoints(unitcircle, (R--(R+100*E)))[0];
pair B = plain.intersectionpoints(unitcircle, (R--(R+100*E)))[1];
pair K = extension(T, T+dir(90)*T, R, R+T-A);
draw(R--B, blue);

filldraw(unitcircle, opacity(0.05)+lightcyan, blue);
filldraw(circumcircle(R, S, K), opacity(0.05)+paleblue, heavycyan);
pair J = -A+2*(projection(A, K)*origin);


filldraw(K--R--A--T--cycle, opacity(0.1)+lightred, red);
draw(A--K, orange);
draw(R--T, orange);

// invert

pair Js = extension(T, T+A-B, R, J);
pair Ks = extension(T, T+A-B, R, K);
draw(K--Ks, heavygreen);
draw(Ks--Js, heavygreen);
draw(Js--B, dotted+blue);
draw(R--Js, dotted+blue);

dot("$T$", T, dir(T));
dot("$S$", S, dir(355));
dot("$R$", R, dir(270));
dot("$A$", A, dir(225));
dot("$B$", B, dir(315));
dot("$K$", K, dir(200));
dot("$J$", J, dir(180));
dot("$J^\ast$", Js, dir(Js));
dot("$K^\ast$", Ks, dir(Ks));

/* TSQ Source:

!size(10cm);
T = dir 100
S = dir 165 R355
R = 2*S-T R270
E := dir 0
A = IP unitcircle R--(R+100*E) R225
B = OP unitcircle R--(R+100*E) R315
K = extension T T+dir(90)*T R R+T-A R200
T--K blue
R--B blue

unitcircle 0.05 lightcyan / blue
circumcircle R S K 0.05 paleblue / heavycyan
J = -A+2*foot origin A K R180


K--R--A--T--cycle 0.1 lightred / red
A--K orange
R--T orange

// invert

J* = extension T T+A-B R J
K* = extension T T+A-B R K
K--Ks heavygreen
Ks--Js heavygreen
Js--B dotted blue
R--Js dotted blue

*/
\end{asy}
