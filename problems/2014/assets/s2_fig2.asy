\begin{asy}
unitsize(0.8cm);
usepackage("chessfss");
filldraw(box( (0,0), (3,3) ), opacity(0.2)+palered, black+1);
filldraw(box( (3,0), (6,3) ), opacity(0.2)+lightgreen, black+1);
filldraw(box( (6,0), (9,3) ), opacity(0.2)+lightcyan, black+1);

filldraw(box( (0,3), (3,6) ), opacity(0.2)+lightgreen, black+1);
filldraw(box( (3,3), (6,6) ), opacity(0.2)+lightcyan, black+1);
filldraw(box( (6,3), (9,6) ), opacity(0.2)+palered, black+1);

filldraw(box( (0,6), (3,9) ), opacity(0.2)+lightcyan, black+1);
filldraw(box( (3,6), (6,9) ), opacity(0.2)+palered, black+1);
filldraw(box( (6,6), (9,9) ), opacity(0.2)+lightgreen, black+1);

for (int i=1; i<=8; ++i) {
  if ( (i-3)*(i-6) != 0) {
    draw((0,i)--(9,i), gray);
    draw((i,0)--(i,9), gray);
  }
}

label("\BlackRookOnWhite", (0.5,0.5));
label("\BlackRookOnWhite", (3.5,1.5));
label("\BlackRookOnWhite", (6.5,2.5));

label("\BlackRookOnWhite", (1.5,3.5));
label("\BlackRookOnWhite", (4.5,4.5));
label("\BlackRookOnWhite", (7.5,5.5));

label("\BlackRookOnWhite", (2.5,6.5));
label("\BlackRookOnWhite", (5.5,7.5));
label("\BlackRookOnWhite", (8.5,8.5));
\end{asy}
