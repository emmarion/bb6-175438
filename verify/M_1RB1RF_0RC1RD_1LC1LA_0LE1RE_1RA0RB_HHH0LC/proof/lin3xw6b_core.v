From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The nested deficit chain, pure integers (no machine, no level).
   a = 2^P, Y = c 2^v (c >= 1), 60/13 < a/Y < 75/16 (300 Y < 65 a, 16 a < 75 Y), 0 <= u <= a.
   D = 1536 a^3 (75 Y - 16 a) + low,  low = 5760 a^2 Y - 240 a Y - 1440 a - 12 Y - 3840 u - 876.
   A deficit d of step m (Q = 4^m, Q S = 16 a^4) obeys 45 d = 24 S + 150 - Q D.
   core: in the range 4m + v <= P+1, d > 0 forces 4m + v + 3 <= P, and |d| >= a^3 (the 2-adic reason: 45 d Q = 384 a^3 N - Q^2 low + 150 Q,
   N = a (1 + 64 Q^2) - 300 Q^2 Y is a nonzero multiple of 2^min(P, 4m+v+2); nonzero because N = 2a mod 3).
   sliver: modulo 2^v, 15 d is fixed by u and m, so 3d is not within (-15n-14, 10) of 8 * 4^(n+1).
   no_three: 16 * 2^P is never a multiple of 3 (R = 75/16 and R = 60/13 exactly are impossible). *)
Lemma pow2_mod3 n : 0<=n -> exists s,2^n=3*s+1 \/ 2^n=3*s+2.
Proof.
 revert n. apply natlike_ind;[exists 0;left;reflexivity|].
 intros x X (s & [E|E]);rewrite Z.pow_succ_r by exact X;rewrite E.
 - exists (2*s). right. ring.
 - exists (2*s+1). left. ring.
Qed.
Lemma pow4_mod3 n : 0<=n -> exists s,4^n=3*s+1.
Proof.
 revert n. apply natlike_ind;[exists 0;reflexivity|].
 intros x X (s & E). rewrite Z.pow_succ_r by exact X. rewrite E. exists (4*s+1). ring.
Qed.
Lemma no_three P x : 0<=P -> 16*2^P<>3*x.
Proof. intro H. destruct (pow2_mod3 P H) as (s & [E|E]);rewrite E;lia. Qed.
Lemma pow_split b x y : 0<=x -> x<=y -> b^y=b^x*b^(y-x).
Proof. intros H1 H2. rewrite <-Z.pow_add_r by lia. f_equal. ring. Qed.
Lemma mul_ge_one n z : 0<n -> z<>0 -> n<=n*z \/ n*z<=-n.
Proof.
 intros N Z0. destruct (Z.lt_ge_cases 0 z) as [H|H].
 - left. assert (1<=z) by lia. pose proof (Z.mul_le_mono_nonneg_l 1 z n ltac:(lia) H0). lia.
 - right. assert (z<=-1) by lia. pose proof (Z.mul_le_mono_nonneg_l z (-1) n ltac:(lia) H0). lia.
Qed.
Lemma mle x y z : 0<=z -> x<=y -> x*z<=y*z.
Proof. intros. apply Z.mul_le_mono_nonneg_r;lia. Qed.
Lemma no_between n z : 0<n -> 0<n*z -> n*z<n -> False.
Proof. intros N A B. destruct (Z.eq_dec z 0) as [->|Z0];[lia|]. destruct (mul_ge_one n z N Z0);lia. Qed.
Section Core.
Variables P v c u : Z.
Hypothesis P20 : 20<=P.
Hypothesis V4 : 4<=v.
Hypothesis VP : v<=P.
Hypothesis C1 : 1<=c.
Let a := 2^P.
Let Y := c*2^v.
Hypothesis Lo : 300*Y<65*a.
Hypothesis Hi : 16*a<75*Y.
Hypothesis U : 0<=u<=a.
Definition lowT (a Y u:Z) : Z := 5760*(a*a)*Y-240*a*Y-1440*a-12*Y-3840*u-876.
Definition DT (a Y u:Z) : Z := 1536*(a*a*a)*(75*Y-16*a)+lowT a Y u.
Lemma a_ge : 1048576<=a.
Proof. unfold a. change 1048576 with (2^20). apply Z.pow_le_mono_r;lia. Qed.
Lemma v_ge : 16<=2^v.
Proof. change 16 with (2^4). apply Z.pow_le_mono_r;lia. Qed.
Lemma y_ge : 2^v<=Y.
Proof. unfold Y. pose proof v_ge. pose proof (mle 1 c (2^v) ltac:(lia) C1). lia. Qed.
Lemma low_bounds : 0<=lowT a Y u<=1250*(a*a*a).
Proof using P20 V4 VP C1 Lo Hi U.
 pose proof a_ge as A. pose proof y_ge as Yg. pose proof v_ge as Vg. unfold lowT.
 assert (B2:16*a<=Y*a) by (apply mle;lia).
 assert (B1:1048576*(Y*a)<=a*(Y*a)) by (apply mle;[pose proof (mle 0 Y a);lia|lia]).
 assert (B3:300*Y*(a*a)<65*a*(a*a)) by (apply Z.mul_lt_mono_pos_r;[pose proof (mle 1048576 a a);lia|lia]).
 replace (5760*(a*a)*Y) with (5760*(a*(Y*a))) by ring. replace (240*a*Y) with (240*(Y*a)) by ring.
 replace (300*Y*(a*a)) with (300*(a*(Y*a))) in B3 by ring. replace (65*a*(a*a)) with (65*(a*a*a)) in B3 by ring.
 lia.
Qed.
Lemma A3_ge : 1048576<=a*a*a.
Proof. pose proof a_ge. pose proof (mle 1 a a ltac:(lia) ltac:(lia)). pose proof (mle 1 (a*a) a ltac:(lia) ltac:(lia)). lia. Qed.
Lemma D_pos : 0<DT a Y u.
Proof using P20 V4 VP C1 Lo Hi U.
 pose proof low_bounds as (L & _). pose proof A3_ge. unfold DT.
 pose proof (mle 1 (75*Y-16*a) (a*a*a) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma D_mod : exists K,DT a Y u+3840*u+876=2^v*K.
Proof.
 pose proof (pow_split 2 v P ltac:(lia) VP) as E. fold a in E. set (b:=2^(P-v)) in E.
 exists (1536*(a*a*a)*(75*c-16*b)+5760*(a*a)*c-240*a*c-1440*b-12*c).
 unfold DT,lowT. unfold Y. rewrite E. ring.
Qed.
Theorem core m d Q S : 0<=m -> 4*m+v<=P+1 -> Q=2^(2*m) -> Q*S=16*(a*a*a*a) -> 45*d=24*S+150-Q*DT a Y u ->
 (0<d -> 4*m+v+3<=P) /\ (0<d -> a*a*a<=d) /\ (d<=0 -> a*a*a<=-d).
Proof using P20 V4 VP C1 Lo Hi U.
 intros M0 Mv EQ QS Hd.
 pose proof a_ge as A. pose proof low_bounds as (L0 & L1). pose proof A3_ge as A3g.
 set (QQ:=Q*Q).
 assert (EQQ:QQ=2^(4*m)) by (unfold QQ;rewrite EQ,<-Z.pow_add_r by lia;f_equal;ring).
 assert (Q1:1<=Q) by (rewrite EQ;change 1 with (2^0);apply Z.pow_le_mono_r;lia).
 assert (QQ1:Q<=QQ) by (unfold QQ;pose proof (mle 1 Q Q ltac:(lia) Q1);lia).
 set (lw:=lowT a Y u) in *.
 set (N:=a*(1+64*QQ)-300*QQ*Y).
 set (A3:=a*a*a) in *.
 assert (Id:45*(d*Q)=384*(A3*N)-QQ*lw+150*Q).
 { assert (H2:45*(d*Q)=(24*S+150-Q*DT a Y u)*Q) by (rewrite Z.mul_assoc,Hd;reflexivity). rewrite H2. unfold DT. fold lw. unfold N,QQ,A3.
   replace ((24*S+150-Q*(1536*(a*a*a)*(75*Y-16*a)+lw))*Q) with (24*(Q*S)+150*Q-Q*Q*(1536*(a*a*a)*(75*Y-16*a)+lw)) by ring.
   rewrite QS. unfold A3. ring. }
 set (g:=Z.min P (4*m+v+2)).
 assert (G0:0<=g) by (unfold g;lia).
 set (G:=2^g).
 assert (Gp:0<G) by (unfold G;apply Z.pow_pos_nonneg;lia).
 assert (Ndiv:exists z,N=G*z).
 { pose proof (pow_split 2 g P G0 ltac:(unfold g;lia)) as Ea. fold a G in Ea.
   pose proof (pow_split 2 g (4*m+v+2) G0 ltac:(unfold g;lia)) as Eb. fold G in Eb.
   assert (Ey:300*QQ*Y=75*c*2^(4*m+v+2)).
   { unfold Y. rewrite EQQ. replace (4*m+v+2) with (4*m+(v+2)) by ring. rewrite (Z.pow_add_r 2 (4*m) (v+2)) by (first [clear - G0 M0 P20 V4 VP g; lia | clear - V4; lia | lia]).
     rewrite (Z.pow_add_r 2 v 2) by lia. change (2^2) with 4. ring. }
   exists (2^(P-g)*(1+64*QQ)-75*c*2^(4*m+v+2-g)). unfold N. rewrite Ey. rewrite Eb at 1. rewrite Ea at 1. ring. }
 assert (Nnz:N<>0).
 { destruct (pow2_mod3 P ltac:(lia)) as (s & Es). destruct (pow4_mod3 (2*m) ltac:(clear - G0 M0 P20 V4 VP g;lia)) as (t & Et).
   assert (Eq4:QQ=4^(2*m)) by (rewrite EQQ;change 4 with (2^2);rewrite <-Z.pow_mul_r by (clear - G0 M0 P20 V4 VP g;lia);f_equal;ring).
   rewrite Et in Eq4. fold a in Es.
   unfold N. rewrite Eq4. destruct Es as [Es|Es];rewrite Es.
   - replace ((3*s+1)*(1+64*(3*t+1))-300*(3*t+1)*Y) with (3*(65*s+192*s*t+64*t-100*(3*t+1)*Y+21)+2) by ring. lia.
   - replace ((3*s+2)*(1+64*(3*t+1))-300*(3*t+1)*Y) with (3*(65*s+192*s*t+128*t-100*(3*t+1)*Y+43)+1) by ring. lia. }
 destruct Ndiv as (z & Ez).
 assert (Zn:z<>0) by (intro Z0;apply Nnz;rewrite Ez,Z0;ring).
 assert (NG:G<=N \/ N<=-G) by (rewrite Ez;exact (mul_ge_one G z Gp Zn)).
 assert (G8:8*QQ<=G).
 { unfold G,g. destruct (Z.le_ge_cases (4*m+v+2) P) as [H|H].
   - rewrite Z.min_r by lia. rewrite (pow_split 2 (4*m) (4*m+v+2)) by (clear - A Ez G G0 Gp H M0 N Nnz P20 V4 Zn a g;lia). rewrite <-EQQ.
     assert (8<=2^(4*m+v+2-4*m)) by (change 8 with (2^3);apply Z.pow_le_mono_r;lia).
     pose proof (mle 8 (2^(4*m+v+2-4*m)) QQ ltac:(clear - A EQ Ez G G0 Gp H N Nnz P20 Q1 QQ V4 Zn a g;lia) H0). lia.
   - rewrite Z.min_l by lia. assert (2^(4*m+3)<=2^P) by (apply Z.pow_le_mono_r;(clear - A Ez G G0 Gp Mv N Nnz P20 V4 Zn a g;lia)).
     rewrite Z.pow_add_r in H0 by (first [clear - A Ez G G0 Gp H N Nnz P20 V4 VP Zn a g; lia | clear; lia | lia]). rewrite <-EQQ in H0. change (2^3) with 8 in H0. lia. }
 assert (P2:8*(A3*QQ)<=A3*G) by (pose proof (mle (8*QQ) G A3 ltac:(lia) G8);lia).
 assert (P3:QQ*lw<=1250*(A3*QQ)) by (pose proof (mle lw (1250*A3) QQ ltac:(clear - A EQ G0 P20 Q1 QQ V4 a g;lia) ltac:(clear - A3 L1 lw;lia));(clear - A3 H QQ lw;lia)).
 assert (P4:0<=QQ*lw) by (apply Z.mul_nonneg_nonneg;(first [clear - A A3 EQ Ez G G0 Id L0 N P20 P3 Q1 QQ V4 Y a g lw; lia | clear - L0 lw; lia | lia])).
 assert (P5:A3*Q<=A3*QQ) by (pose proof (mle Q QQ A3 ltac:(lia) QQ1);lia).
 assert (P6:1048576*Q<=A3*Q) by (pose proof (mle 1048576 A3 Q ltac:(lia) A3g);lia).
 assert (PG:G<=N -> A3*G<=A3*N) by (intro H;pose proof (mle G N A3 ltac:(lia) H);lia).
 assert (NG2:N<=-G -> A3*N<=-(A3*G)) by (intro H;pose proof (mle N (-G) A3 ltac:(lia) H);lia).
 assert (Nneg:0<d -> 0<N).
 { intro D0. destruct NG as [NG|NG];[(clear - A A3 EQ Ez G G0 Gp N NG Nnz P2 P20 PG Q1 QQ V4 Zn a g;lia)|]. exfalso.
   assert (0<d*Q) by (apply Z.mul_pos_pos;lia). pose proof (NG2 NG). (clear - A A3 EQ Ez G G0 Gp H H0 Id N NG Nnz P2 P20 P4 P5 P6 PG Q1 QQ V4 Zn a g lw; lia). }
 split;[|split].
 - intro D0. pose proof (Nneg D0) as NP.
   assert (E0:4*QQ*(75*Y-16*a)<a) by (unfold N in NP;lia).
   assert (E2:2^v<=75*Y-16*a).
   { pose proof (pow_split 2 v P ltac:(lia) VP) as Ea. fold a in Ea.
     assert (75*Y-16*a=2^v*(75*c-16*2^(P-v))) by (unfold Y;rewrite Ea;ring).
     assert (0<2^v) by (apply Z.pow_pos_nonneg;lia).
     destruct (mul_ge_one (2^v) (75*c-16*2^(P-v)) H0 ltac:(intro E;rewrite E in H;(clear - H Hi N Y a; lia)));(first [clear - A3 Ea H1 Hi N QQ Y a; lia | clear - A3 Ea H1 N QQ Y a; lia | lia]). }
   assert (E3:4*QQ*2^v<a) by (pose proof (mle (2^v) (75*Y-16*a) (4*QQ) ltac:((clear - A A3 D0 EQ Ez G G0 Id N NG Nneg Nnz P20 P3 P4 QQ V4 a g lw; lia)) E2);(clear - A A3 D0 EQ Ez G G0 G8 Gp H Id N NG NG2 Nneg Nnz P2 P20 P4 P5 P6 PG Q1 QQ QQ1 V4 Y Zn a g lw; lia)).
   assert (E4:2^(4*m+v+2)<2^P).
   { replace (4*m+v+2) with (4*m+(v+2)) by ring. rewrite Z.pow_add_r,Z.pow_add_r by (first [clear - A A3 D0 EQ Ez G G0 Gp Id M0 N NG NG2 Nneg Nnz P2 P20 P4 P5 P6 PG Q1 QQ V4 VP Zn a g lw; lia | clear - V4; lia | clear; lia | lia]). rewrite <-EQQ. change (2^2) with 4. fold a. lia. }
   apply Z.pow_lt_mono_r_iff in E4;lia.
 - intro D0. pose proof (Nneg D0) as NP. assert (G<=N) by (destruct NG;(clear - A A3 D0 EQ Ez G G0 H Id N NG2 Nneg Nnz P2 P20 P4 P5 P6 Q1 QQ V4 a g lw;lia)). pose proof (PG H).
   apply (Z.mul_le_mono_pos_r _ _ Q);(clear - A A3 D0 EQ G G0 H H0 Id N NG NG2 Nneg Nnz P2 P20 P3 P5 Q1 QQ V4 a g lw;lia).
 - intro D0. destruct NG as [NG|NG].
   + exfalso. pose proof (PG NG). assert (d*Q<=0) by (pose proof (mle d 0 Q ltac:(lia) D0);lia). (clear - A A3 EQ G G0 H H0 Id N NG Nnz P2 P20 P3 Q1 QQ V4 a g lw; lia).
   + pose proof (NG2 NG). apply (Z.mul_le_mono_pos_r _ _ Q);(first [clear - A A3 EQ Ez G G0 H Id N NG Nnz P2 P20 P4 P5 P6 Q1 QQ V4 a g lw; lia | clear - Q1; lia | lia]).
Qed.
Theorem sliver m d Q S n V : 0<=m -> 4*m+v+3<=P -> Q=2^(2*m) -> 45*d=24*S+150-Q*DT a Y u ->
 (exists s,S=2^v*s) -> (exists x,V=2^v*x) -> 0<=n<=2*P+1 -> Q*(3840*u+876)+450*P+810<2^v ->
 ~(8*V-15*n-14<3*d<8*V+10).
Proof using P20 V4 VP C1 Lo Hi U.
 intros M0 Mv EQ Hd (s & Es) (x & Ex) Nb Bq (R1 & R2).
 destruct D_mod as (K & EK).
 assert (Q1:1<=Q) by (rewrite EQ;change 1 with (2^0);apply Z.pow_le_mono_r;lia).
 assert (Mp:0<2^v) by (apply Z.pow_pos_nonneg;lia).
 assert (ET:150+Q*(3840*u+876)-15*(3*d-8*V)=2^v*(120*x-24*s+Q*K)).
 { assert (E1:DT a Y u=2^v*K-3840*u-876) by lia. rewrite E1 in Hd. rewrite Es in Hd. rewrite Ex. lia. }
 assert (0<=Q*(3840*u+876)) by (apply Z.mul_nonneg_nonneg;lia).
 apply (no_between (2^v) (120*x-24*s+Q*K) Mp);rewrite <-ET;lia.
Qed.
End Core.
