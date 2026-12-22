\begin{asy}
    pair X = dir(110);
    pair W = dir(210);
    pair Y = dir(330);
    pair Z = dir(280);
    draw(unitcircle, blue);
    draw(W--X--Y--Z--cycle);
    draw(W--Y, red);

    pair a = midpoint(W--X);
    pair c = midpoint(X--Y);
    pair b = midpoint(Y--Z);
    pair d = midpoint(Z--W);

    dot("$X$", X, dir(X));
    dot("$W$", W, dir(W));
    dot("$Y$", Y, dir(Y));
    dot("$Z$", Z, dir(Z));

    label("$a$", a, dir(a));
    label("$b$", b, -dir(b));
    label("$c$", c, dir(c));
    label("$d$", d, -dir(d));
    label(minipage("\begin{align*} & \sqrt{a^2-ac+c^2} \\ =& \sqrt{b^2+bd+d^2}\end{align*}"), (W+Y)/2, dir(90), red);
  \end{asy}
