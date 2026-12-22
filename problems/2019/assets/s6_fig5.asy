\begin{asy}
size(10cm);
pair P = dir(190);
pair E = dir(220);
pair F = dir(-40);
pair T = 2*E*F/(E+F);
pair K = extension(E, F, P, T);
pair L = -P+2*(projection(P, K)*origin);
pair W = projection(E, F)*L;
pair Z = -L+2*(projection(L, W)*origin);
pair D = extension(E, F, P, P+dir(90)*(P-K));
pair T = projection(D, L)*K;
pair I = reflect(E, F)*P;
pair H = extension(P, Z, W, I);
pair N = -E+2*(projection(E, H)*circumcenter(P, D, E));
pair M = -F+2*(projection(F, H)*circumcenter(P, D, F));

filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
draw(P--E--F--cycle, blue);
draw(D--E, blue);
draw(D--P--L--cycle, deepcyan);
draw(T--K, deepcyan);

draw(E--Z, orange);
draw(F--Z, orange);
draw(H--Z, orange);
draw(L--Z, orange);

filldraw(circumcircle(P, D, E), opacity(0.1)+lightgreen, deepgreen);
filldraw(circumcircle(P, D, F), opacity(0.1)+lightgreen, deepgreen);
draw(E--H, gray);
draw(W--H, gray);
draw(F--M, gray);

clip(box((-3,-2.3), (1.5,1.5)));

dot("$P$", P, dir(110));
dot("$E$", E, dir(135));
dot("$F$", F, dir(350));
dot("$K$", K, dir(70));
dot("$L$", L, dir(270));
dot("$W$", W, dir(45));
dot("$Z$", Z, dir(Z));
dot("$D$", D, dir(D));
dot("$T$", T, dir(270));
dot("$I$", I, dir(315));
dot(H);
dot("$N$", N, dir(100));
dot("$M$", M, dir(M));

/* TSQ Source:

P = dir 190 R110
E = dir 220 R135
F = dir -40 R350
T := 2*E*F/(E+F)
K = extension E F P T R70
L = -P+2*foot origin P K R270
W = foot L E F R45
Z = -L+2*foot origin W L
D = extension E F P P+dir(90)*(P-K)
T = foot K D L R270
I = -P+2*foot P E F R315
H .= extension P Z W I
N = -E+2*foot circumcenter P D E H E R100
M = -F+2*foot circumcenter P D F H F

unitcircle 0.1 lightcyan / blue
P--E--F--cycle blue
D--E blue
D--P--L--cycle deepcyan
T--K deepcyan

E--Z orange
F--Z orange
H--Z orange
L--Z orange

circumcircle P D E 0.1 lightgreen / deepgreen
circumcircle P D F 0.1 lightgreen / deepgreen
E--H gray
W--H gray
F--M gray

! clip(box((-3,-2.3), (1.5,1.5)));

*/
\end{asy}
