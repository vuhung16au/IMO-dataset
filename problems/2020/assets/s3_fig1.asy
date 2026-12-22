\begin{asy}
size(12cm);
// picture box;

pair A = 0.5*dir(135);
pair C = 0.5*dir(225);
pair D = 0.5*dir(315);
pair B = 0.5*dir(45);

path boxoutline = (dir(135)+dir(200)*0.4)--dir(135)--dir(225)
    --dir(315)--dir(45)--(dir(45)+dir(-20)*0.4);

transform[] t = new transform[5];
for (int i=0; i<5; ++i) {
  t[i] = shift(3.4*dir(90+72*i));
  draw(t[i]*boxoutline, brown+1.5);
  label("Box " + array("ABCDE")[i], t[i]*dir(-90), brown);
}

void rope(pair X, pair Y, string s1, string s2, pen p) {
  draw(X--Y, p);
  dot(s1, X, dir(-90), p + fontsize(9pt));
  dot(s2, Y, dir(-90), p + fontsize(9pt));
}
rope(t[0]*A, t[0]*B, "1", "20", blue);
rope(t[0]*C, t[1]*A, "4", "17", deepgreen);
rope(t[0]*D, t[3]*D, "3", "18", deepgreen);
rope(t[1]*B, t[4]*A, "8", "13", blue);
rope(t[1]*D, t[4]*C, "7", "14", deepgreen);
rope(t[4]*B, t[2]*A, "15", "6", deepgreen);
rope(t[1]*C, t[2]*B, "11", "10", blue);
rope(t[4]*D, t[3]*B, "9", "12", blue);
rope(t[2]*C, t[3]*A, "19", "2", blue);
rope(t[2]*D, t[3]*C, "5", "16", deepgreen);

/*
for (int i=0; i<=3; ++i) {
  dot(box, 0.5*dir(45+90*i));
}
*/
\end{asy}
