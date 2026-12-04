default(parisize, "128M");
default(realprecision, 38);
two_rank(v) = sum(i=1, #v, v[i] % 2 == 0);
print("VERSION=", version());

\\ The manual's example: bnf.fu is the integer placeholder 0, yet flag=1 works.
b = bnfinit(x^3 + 2^2^3 + 1);
print("DOC_FIELD_CLGP=", b.clgp);
print("DOC_FIELD_FU_TYPE=", type(b.fu));
print("DOC_FIELD_FU_PLACEHOLDER=", b.fu == 0);
print("DOC_FIELD_FLAG1=", bnfcertify(b, 1));

\\ Exact real-quadratic control.  Full certification independently verifies C2.
k = bnfinit(x^2 - 10);
print("QUADRATIC_DISC=", k.disc);
print("QUADRATIC_CLGP=", k.clgp);
print("QUADRATIC_FU=", k.fu);
P = idealprimedec(k, 2)[1];
print("P=", P);
print("P_CLASS_COORD=", bnfisprincipal(k, P, 0));
print("P_SQUARED=", idealhnf(k, idealmul(k, P, P)));
print("PRINCIPAL_2=", idealhnf(k, 2));
print("P2_EQUALS_PRINCIPAL_2=", idealhnf(k, idealmul(k, P, P)) == idealhnf(k, 2));
print("QUADRATIC_FLAG1=", bnfcertify(k, 1));
print("QUADRATIC_FLAG0=", bnfcertify(k));
print("QUADRATIC_TWO_RANK=", two_rank(k.cyc));
s = bnfsunit(k, [P]);
print("LOCALIZED_CLGP=", s[5]);
print("LOCALIZED_TWO_RANK=", two_rank(s[5][2]));

\\ Odd-power control: Q is nonprincipal, Q^3 is principal, and Cl=C3.
j = bnfinit(x^2 + 23);
Q = idealprimedec(j, 2)[1];
print("ODD_FIELD_DISC=", j.disc);
print("ODD_FIELD_CLGP=", j.clgp);
print("Q_CLASS_COORD=", bnfisprincipal(j, Q, 0));
print("Q_NONPRINCIPAL=", bnfisprincipal(j, Q, 0) != 0);
print("Q3_CLASS_COORD=", bnfisprincipal(j, idealpow(j, Q, 3), 0));
print("Q3_PRINCIPAL=", bnfisprincipal(j, idealpow(j, Q, 3), 0) == 0);
print("ODD_FIELD_FLAG0=", bnfcertify(j));

\\ Show the source's phase-1/phase-2 split on a tiny certified field.
default(debug, 1);
print("DEBUG_FLAG1_BEGIN");
print("DEBUG_FLAG1_RESULT=", bnfcertify(k, 1));
print("DEBUG_FLAG0_BEGIN");
print("DEBUG_FLAG0_RESULT=", bnfcertify(k));
default(debug, 0);
