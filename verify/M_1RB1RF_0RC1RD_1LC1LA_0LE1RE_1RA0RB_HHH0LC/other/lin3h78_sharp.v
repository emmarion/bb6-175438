From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e92_inv lin3e547_product lin3e27_geo lin3e302_slope lin3e302_pure lin3e20_zone lin3e223_place lin3e514_deficit lin3e549_second lin3e566_weight lin3e566_law lin3e39_inst lin3e525_plan lin3e227_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cubic_bracket c3 c2 c1 c0 x : 1<=x -> 0<=c2 -> 0<=c1 -> 0<=c0 ->
 (c3-c2-c1)*(x*x*x)<=c3*(x*x*x)-c2*(x*x)-c1*x+c0<=(c3+c0)*(x*x*x).
Proof.
 intros X C2 C1 C0. assert (Y:x<=x*x) by nia. assert (T:x*x<=x*x*x) by nia.
 set (y:=x*x) in *. set (z:=x*x*x) in *.
 assert (A:c2*y<=c2*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (B:c1*x<=c1*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:c0*1<=c0*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Definition C3 l := 262144*((lamNext l-1)*(l*muL l^3-muL l*muL l)).
Definition C2n l := 2048*((lamNext l-1)*((1+4*l)*(muL l*muL l))).
Definition C1n l := 128*((muL l*muL l)*(lamNext l-1)).
Definition C0 l := l*muL l^3+(1+4*l)*(muL l*muL l)+4*muL l*lamNext l.
Definition lowC l := C3 l-C2n l-C1n l.
Definition highC l := C3 l+C0 l.
Definition fLo l := spread l*lowC l.
Definition fHi l := spread l*highC l.
Lemma slope_cubic l x :
 slope l (128*x) (1024*(x*x))=C3 l*(x*x*x)-C2n l*(x*x)-C1n l*x+C0 l.
Proof. unfold slope,C3,C2n,C1n,C0. cbv zeta. generalize (lamNext l) (muL l). intros. ring. Qed.
Lemma slope_bracket l x : 1<=x -> 0<=l -> 0<=muL l -> 1<=lamNext l ->
 lowC l*(x*x*x)<=slope l (128*x) (1024*(x*x))<=highC l*(x*x*x).
Proof.
 intros X L M N. rewrite slope_cubic. unfold lowC,highC.
 assert (Q:0<=muL l*muL l) by (apply Z.mul_nonneg_nonneg;assumption).
 apply cubic_bracket;[exact X| | |].
 - unfold C2n. repeat apply Z.mul_nonneg_nonneg;lia.
 - unfold C1n. repeat apply Z.mul_nonneg_nonneg;lia.
 - unfold C0. assert (0<=muL l^3) by (apply Z.pow_nonneg;exact M).
   assert (0<=l*muL l^3) by (apply Z.mul_nonneg_nonneg;assumption).
   assert (0<=(1+4*l)*(muL l*muL l)) by (apply Z.mul_nonneg_nonneg;lia).
   assert (0<=4*muL l*lamNext l) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Lemma factor_bracket P l : 0<=l -> 0<=muL l -> 1<=lamNext l -> 0<=spread l ->
 let x:=4^Z.of_nat P in fLo l*(x*x*x)<=factor P l<=fHi l*(x*x*x).
Proof.
 intros L M N S x. unfold factor,multiplier,fLo,fHi.
 assert (E:4^Z.of_nat (2*P+5)=1024*(x*x)).
 { unfold x. replace (Z.of_nat (2*P+5)) with (Z.of_nat P+Z.of_nat P+5) by lia.
   rewrite !Z.pow_add_r by lia. change (4^5) with 1024. ring. }
 rewrite E. fold x.
 assert (X:1<=x) by (unfold x;apply (Z.pow_le_mono_r 4 0);lia).
 destruct (slope_bracket l x X L M N) as [A B].
 rewrite <-(Z.mul_assoc (spread l) (lowC l)),<-(Z.mul_assoc (spread l) (highC l)).
 split;apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Lemma scale_bracket f flo fhi c v vlo vhi q r :
 0<=flo -> 0<=q -> 0<=c -> 0<=vlo -> 0<=r -> flo*q<=f<=fhi*q -> vlo*r<=v<=vhi*r ->
 (flo*(c*vlo))*(q*r)<=f*(c*v)<=(fhi*(c*vhi))*(q*r).
Proof.
 intros F Q C V R [A B] [D E].
 assert (P1:0<=flo*q) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P2:0<=vlo*r) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P3:0<=c*(vlo*r)) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P4:c*(vlo*r)<=c*v) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (P5:c*v<=c*(vhi*r)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 split.
 - replace ((flo*(c*vlo))*(q*r)) with ((flo*q)*(c*(vlo*r))) by ring.
   apply Z.mul_le_mono_nonneg;assumption.
 - replace ((fhi*(c*vhi))*(q*r)) with ((fhi*q)*(c*(vhi*r))) by ring.
   apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma pow_next P : 4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4.
Proof.
 unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Definition mLo := 267911425*267911425*255*(2*1024*266863875*128-2*1024*1046525-1021*128).
Definition mHi := 267911425*267911425*(255*(2*1024*266863875*128+4)+1).
Lemma magnify_bracket ka : (3<=ka)%nat ->
 let a:=4^Z.of_nat (PK ka) in mLo*(a*a*a)<=magnify ka<=mHi*(a*a*a).
Proof.
 intros K a.
 assert (S:upperSlope ka=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4)
   by (unfold upperSlope;rewrite (lin3e38_l1c.FF_A ka K);reflexivity).
 assert (X:1<=a) by (unfold a;apply (Z.pow_le_mono_r 4 0);lia).
 unfold magnify. rewrite S.
 pose proof (cubic_bracket (2*1024*266863875*128) (2*1024*1046525) (1021*128) 4 a X
   ltac:(lia) ltac:(lia) ltac:(lia)) as B.
 assert (T:1<=a*a*a) by nia.
 unfold mLo,mHi. revert B T. generalize (a*a*a) (a*a). intros z y B T. lia.
Qed.
Lemma bq_bracket ka : 2^9<=base_power ka ->
 let w:=base_power ka in 9600*(w*w*w)<=5*Bq ka-1<=9601*(w*w*w).
Proof.
 unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by lia.
 generalize (2^pK ka). intros w H.
 change (2^9) with 512 in H. change (2^7) with 128. change (2^5) with 32. change (2^2) with 4.
 replace (w^3) with (w*w*w) by ring. replace (w^2) with (w*w) by ring.
 assert (A:480*(w*w)<=w*w*w) by nia. assert (B:w<=w*w) by nia. lia.
Qed.
Local Transparent balanceAt.
Lemma start_form ka : (6<=ka)%nat ->
 startMass ka=magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)).
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass. rewrite amount_at. unfold balanceAt.
 change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F). reflexivity.
Qed.
Local Opaque balanceAt.
Definition unitZ ka :=
 let x3:=4^Z.of_nat (upstairs ka) in let x2:=4^Z.of_nat (upperP ka) in
 let a:=4^Z.of_nat (PK ka) in let w:=base_power ka in
 (x3*x3*x3)*((x2*x2*x2)*((a*a*a)*(w*w*w))).
Definition KLO ka :=
 fLo lam3*((muL lam3*lam3^3)*(fLo lam2*((muL lam2*lam2^2)*(mLo*((17*Yq ka 20 5)*9600))))).
Definition KHI ka :=
 fHi lam3*((muL lam3*lam3^3)*(fHi lam2*((muL lam2*lam2^2)*(mHi*((17*Yq ka 20 5)*9601))))).
Theorem third_bracket ka : (6<=ka)%nat -> 2^9<=base_power ka ->
 KLO ka*unitZ ka<=thirdBase ka<=KHI ka*unitZ ka.
Proof.
 intros K W. assert (K3:(3<=ka)%nat) by lia.
 pose proof (bq_bracket ka W) as HBq. pose proof (magnify_bracket ka K3) as Mg. cbv zeta in HBq,Mg.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 assert (Y:0<=17*Yq ka 20 5) by (assert (0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;auto;lia);lia).
 pose proof (factor_bracket (upperP ka) lam2 ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)) as F2.
 pose proof (factor_bracket (upstairs ka) lam3 ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)) as F3.
 cbv zeta in F2,F3.
 assert (C2:0<=muL lam2*lam2^2) by (vm_compute;discriminate).
 assert (C3p:0<=muL lam3*lam3^3) by (vm_compute;discriminate).
 assert (L2:0<=fLo lam2) by (vm_compute;discriminate).
 assert (L3:0<=fLo lam3) by (vm_compute;discriminate).
 assert (M0:0<=mLo) by (vm_compute;discriminate).
 unfold thirdBase,childWeight,KLO,KHI,unitZ. cbv zeta.
 replace (basePrice ka) with (factor (upperP ka) lam2*((muL lam2*lam2^2)*startMass ka))
   by (unfold basePrice;generalize (factor (upperP ka) lam2) (muL lam2) (lam2^2) (startMass ka);intros;ring).
 rewrite (start_form ka K).
 set (x3:=4^Z.of_nat (upstairs ka)) in *. set (x2:=4^Z.of_nat (upperP ka)) in *.
 set (a:=4^Z.of_nat (PK ka)) in *. set (w:=base_power ka) in *.
 assert (X3:0<=x3*x3*x3) by (unfold x3;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (X2:0<=x2*x2*x2) by (unfold x2;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xa:0<=a*a*a) by (unfold a;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xw:0<=w*w*w) by (unfold w,base_power;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (N96:0<=9600) by lia.
 pose proof (scale_bracket _ _ _ (17*Yq ka 20 5) _ _ _ _ _ M0 Xa Y N96 Xw Mg HBq) as S1.
 assert (P1:0<=mLo*(17*Yq ka 20 5*9600)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:0<=a*a*a*(w*w*w)) by (apply Z.mul_nonneg_nonneg;assumption).
 pose proof (scale_bracket _ _ _ (muL lam2*lam2^2) _ _ _ _ _ L2 X2 C2 P1 Q1 F2 S1) as S2.
 assert (P2:0<=fLo lam2*(muL lam2*lam2^2*(mLo*(17*Yq ka 20 5*9600)))).
 { apply Z.mul_nonneg_nonneg;[exact L2|apply Z.mul_nonneg_nonneg;assumption]. }
 assert (Q2:0<=x2*x2*x2*(a*a*a*(w*w*w))) by (apply Z.mul_nonneg_nonneg;assumption).
 replace (muL lam3*(lam3^3*(factor (upperP ka) lam2*(muL lam2*lam2^2*(magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)))))))
   with (muL lam3*lam3^3*(factor (upperP ka) lam2*(muL lam2*lam2^2*(magnify ka*(17*Yq ka 20 5*(5*Bq ka-1))))))
   by (generalize (muL lam3) (lam3^3);intros;ring).
 exact (scale_bracket _ _ _ (muL lam3*lam3^3) _ _ _ _ _ L3 X3 C3p P2 Q2 F3 S2).
Qed.
