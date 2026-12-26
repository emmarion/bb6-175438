From Coq Require Import ZArith Lia.
From L3 Require Import lin3xx5_rest.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xx5_far: THE CELLS BEHIND THE STOP'S SHORT WORD, EXACTLY, AND HOW CLOSE THEY CAN COME TO A RUNG CUT.  Pure integers, no level.
   a = 2^pK, X = 16 a^4, m = the pair's amount = t0 o (t0 = 2^s, o odd), a = 8 t0 al (2^(s+3) divides a), Y6 = N4 m, 5 Y6 < a.
   rest_exact : 60 r = 61440 X^2 - 1920 X - 2400 a - 6400 u - 360 P - 1820 + 1021 B m (1025 - 33456000 X),  B = Bp a.
   far_cut    : for need = (128 U X^2 - 8)/3 + delta, d = need - r and any cut c L with 3 L = 8 t0 be - 1:
                |180 (d - c L) - 3 S - 60 c| >= 4 t0,  S = 6400 u + 360 P + 1660 + 60 delta  (2-adic: the odd part 3*1021*1025*o survives).
   far_zero   : |d| >= X once t0 >= 8 (the a^4-part of d is X G with G = 512 t0 (odd + 2 W)). *)
Local Notation N4 := (1021*256*1021).
Lemma abs_ge t q : 1<=Z.abs q -> Z.abs t<=Z.abs (t*q).
Proof. intro H. rewrite Z.abs_mul. assert (0<=Z.abs t) by lia. nia. Qed.
Lemma odd_ab k W n : n mod 2=1 -> 1<=Z.abs (n*(2*k+1)+2*W).
Proof. intro N. pose proof (Z.div_mod n 2 ltac:(lia)). rewrite N in H. lia. Qed.
Lemma bp_bound a : 1<=a -> 0<=Bp a<=40320*(a*a*a).
Proof.
 intro A. unfold Bp. assert (A2:1<=a*a) by nia. assert (A3:a*a<=a*a*a) by nia. assert (A4:a<=a*a) by nia. lia.
Qed.
Section Far.
Variables a X P u m t0 o j al U de w c r : Z.
Hypothesis HX : X=16*(a*a*a*a).
Hypothesis Hw : 60*w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(u*X)-2400*a-6400*u-1164.
Hypothesis Hc : 15*c=Bp a*(N4*m)-480*a-1280*u-292.
Hypothesis Hr : 15*r=15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76).
Lemma rest_exact : 60*r=61440*(X*X)-1920*X-2400*a-6400*u-360*P-1820+1021*Bp a*m*(1025-33456000*X).
Proof.
 replace (60*r) with (4*(15*r)) by ring. rewrite Hr.
 replace (4*(15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76))) with (60*w-360*P-960-128*X*(15*c)+45056*(X*X)+304) by ring.
 rewrite Hw,Hc. ring.
Qed.
Hypothesis Hm : m=t0*o.
Hypothesis Ho : o=2*j+1.
Hypothesis Ha : a=8*t0*al.
Definition dN (need:Z) := need-r.
Hypothesis T0 : 0<=t0.
Theorem far_cut need L be cc : 3*need=128*U*(X*X)-8+3*de -> 3*L=8*t0*be-1 ->
 4*t0<=Z.abs (180*(dN need-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc).
Proof.
 intros Hn HL. pose proof rest_exact as RE. unfold dN.
 set (W:=-3*1021*1025*t0*o*80*al*(480*(a*a)+24*a-1)+3*1021*33456000*16*t0*o*Bp a*al*(a*a*a)+3*(2560*U-61440)*256*al*(a*a*a*a*a*a*a)
   +5760*16*al*(a*a*a)+7200*al-60*cc*be).
 assert (E:180*(need-r-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc=4*t0*(3*1021*1025*o+2*W)).
 { assert (E1:180*(need-r-cc*L)=60*(3*need)-3*(60*r)-60*cc*(3*L)) by ring. rewrite E1,Hn,HL,RE. clear E1.
   unfold W. clear -HX Hm Ha. rewrite HX,Hm. unfold Bp. rewrite Ha. ring. }
 rewrite E,Ho. replace (Z.abs (4*t0)) with (4*t0) in |- * by (symmetry;apply Z.abs_eq;lia).
 pose proof (abs_ge (4*t0) _ (odd_ab j W (3*1021*1025) eq_refl)) as A. rewrite Z.abs_eq in A by lia. exact A.
Qed.
Hypothesis T8 : 8<=t0.
Hypothesis Al : 1<=al.
Hypothesis Hsz : 5*(N4*m)<a.
Hypothesis M0 : 0<=m.
Theorem far_zero need : 1024<=a -> 3*need=128*U*(X*X)-8+3*de -> 0<=U<=4 -> Z.abs (6400*u+360*P+1660+60*de)<=a ->
 X<=Z.abs (dN need).
Proof.
 intros AB Hn Hu Hs. pose proof rest_exact as RE. unfold dN.
 assert (A1:1<=a) by (rewrite Ha;clear -T8 Al;nia).
 set (W:=1021*20910000*t0*o*al*(480*(a*a)+24*a-1)+(320*U-7680)*al*(a*a*a)).
 set (G:=(2560*U-61440)*16*(a*a*a*a)+1021*33456000*Bp a*m).
 assert (EG:G=512*t0*(-1021*261375*o+2*W)).
 { unfold G,W. clear -Hm Ha. rewrite Hm. unfold Bp. replace (a*a*a*a) with (a*(a*a*a)) by ring. rewrite Ha. ring. }
 assert (GB:512*t0<=Z.abs G).
 { rewrite EG,Ho. pose proof (abs_ge (512*t0) _ (odd_ab j W (-1021*261375) eq_refl)) as A. rewrite Z.abs_eq in A by lia. exact A. }
 assert (E:60*(need-r)=X*G-1021*1025*Bp a*m+1920*X+2400*a+(6400*u+360*P+1660+60*de)).
 { assert (E1:60*(need-r)=20*(3*need)-60*r) by ring. rewrite E1,Hn,RE. unfold G. clear -HX. rewrite HX. ring. }
 pose proof (bp_bound a A1) as B0.
 assert (Q1:Bp a*m<=40320*(a*a*a)*m) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Q2:(a*a*a)*(5*(N4*m))<=(a*a*a)*a) by (apply Z.mul_le_mono_nonneg_l;[clear -A1;nia|lia]).
 assert (Q3:0<=Bp a*m) by (apply Z.mul_nonneg_nonneg;lia).
 assert (X0:0<=X) by (rewrite HX;clear -A1;nia).
 assert (XG:X*(512*t0)<=X*Z.abs G) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X8:X*4096<=X*(512*t0)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Xa:2400*a+a<=X) by (rewrite HX;clear -AB;assert (a*1024<=a*(a*a*a)) by (apply Z.mul_le_mono_nonneg_l;nia);nia).
 assert (AX:Z.abs (X*G)=X*Z.abs G) by (rewrite Z.abs_mul;f_equal;apply Z.abs_eq;lia).
 replace (a*a*a*a) with ((a*a*a)*a) in HX by ring.
 replace (40320*(a*a*a)*m) with (40320*((a*a*a)*m)) in Q1 by ring.
 replace ((a*a*a)*(5*(N4*m))) with (5*N4*((a*a*a)*m)) in Q2 by ring.
 replace (1021*1025*Bp a*m) with (1021*1025*(Bp a*m)) in E by ring.
 clear -E Q1 Q2 Q3 XG X8 Xa AX HX Hs X0.
 generalize dependent (X*Z.abs G). generalize dependent (X*G). generalize dependent (Bp a*m). generalize dependent (a*a*a*m). intros. lia.
Qed.
End Far.
