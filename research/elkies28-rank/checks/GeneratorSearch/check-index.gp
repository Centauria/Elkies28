A=-35676022072134269484503481261046298223875964999429256003; C=-81734190921553911625559669772737848345984148653181341176726216553622238508296306498; h=x^3+A*x+C; P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121]; nf=nfinit([h,P]); print("zk=",nf.zk); print("disc=",nf.disc); print("index:");
k=3436517841995946837496929249; c1=64023127168000; xiD=11892007357378089828167827087015432741291999003664280001;
ee=Mod((x^2-k*x-2*xiD)/c1,h); print("minpoly_eta=",minpoly(ee));
print("ee+theta=",minpoly(ee+Mod(x,h)));
q=minpoly(ee); Dq=poldisc(q); Dh=poldisc(h);
print("q:",q);print("Dq:",Dq);print("Dfield:",nf.disc);print("Dq/nf.disc:",Dq/nf.disc);
print("v2 q,h,D:",[valuation(Dq,2), valuation(Dh,2), valuation(nf.disc,2)]);
print("eta integral denominator?",denominator(content(q)));
for(i=1,3, cp=minpoly(Mod(nf.zk[i],h)); print(i,":",cp,":",poldisc(cp)/nf.disc));
quit
