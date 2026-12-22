\begin{asy}
unitsize(0.85cm);
int[] a = {1,2,2,2,2,2,3,4,1,2,6,1,3,2,7,1,4,2,8,1,5,1,6,2,9,1,7,2,10,1,8,2,11,1,9,2,12};
int N = 8;

// Red X region
fill(box((4,4),(11,12)), lightgray);
draw((4,4)--(11,12), red+1.4);
draw((11,4)--(4,12), red+1.4);

filldraw(shift(0,0)*unitsquare, palered, black+1);
filldraw(shift(1,0)*unitsquare, palered, black+1);
filldraw(shift(2,0)*unitsquare, palered, black+1);
filldraw(shift(3,0)*unitsquare, palered, black+1);
filldraw(shift(1,1)*unitsquare, palered, black+1);
filldraw(shift(1,2)*unitsquare, palered, black+1);
filldraw(shift(1,3)*unitsquare, palered, black+1);
filldraw(shift(1,4)*unitsquare, palered, black+1);

for (int i=N; i<a.length-1; ++i) {
  filldraw(shift(a[i]-1, a[i+1]-1)*unitsquare, paleyellow, black+1);
}
draw((0,0)--(4,0)--(4,1)--(2,1)--(2,5)--(1,5)--(1,1)--(0,1)--cycle, brown+2);
label("$\boxed{N}$", (a[N-1]-0.5, a[N]-0.5), fontsize(14pt));

void draw_arrow(int k, pen p) {
  draw((a[k-1]-0.5,a[k]-0.5)--(a[k]-0.5,a[k+1]-0.5),
    p, EndArrow(TeXHead), Margin(2,2));
}

draw((2,0)--(2,-0.7), deepgreen);
draw((4,12)--(4,-0.7), deepgreen);
label("$L$", (2,-0.7), dir(-90), deepgreen);
label("$M$", (4,-0.7), dir(-90), deepgreen);
draw((4,4)--(11,4), deepgreen);

for (int j=1; j<=11; ++j) {
  label("$"+(string)j+"$", (j-0.5,0), dir(-90), blue+fontsize(10pt));
}


// Figure 2: claim with C
filldraw(shift(a[18]-1, a[19]-1)*unitsquare, yellow, black+2);
filldraw(shift(a[19]-1, a[20]-1)*unitsquare, yellow, black+2);
filldraw(shift(a[30]-1, a[31]-1)*unitsquare, yellow, black+2);
filldraw(shift(a[31]-1, a[32]-1)*unitsquare, yellow, black+2);
draw_arrow(19, blue+1.1);
draw_arrow(31, blue+1.1);

for (int i=N; i<a.length-1; ++i) {
  label("$"+(string)(i+1)+"$", (a[i]-0.5, a[i+1]-0.5), fontsize(12pt));
}
\end{asy}
