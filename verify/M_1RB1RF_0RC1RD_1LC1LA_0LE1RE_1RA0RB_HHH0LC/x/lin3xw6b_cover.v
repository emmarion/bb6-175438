From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv3_cover lin3xv3_lwin lin3xv3_lsite lin3xw6_chain lin3xw6_cover lin3xw6b_core lin3xw6b_land lin3e368_origin lin3e83_law lin3e35_kap lin3e699_pin lin3e699_guard lin3e787_stop lin3w24_room lin3e92_crossz lin3e92_inv lin3e108_end lin3xe0_num lin3e27_geo.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover lin3xv3_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw6b_cover: THE CROSSFOUR GAP CUT TO THE BAND 75/16 < R < 19208/4091 (R = 2^pK k / w, w = 1021*256*1021*measured k (lastTurn k)).
   w_form / head_Y: w = Y_head = c * 2^v with c = 1479 cqK 1021^(2q+9), v = 90 + 16 q (q = lastTurn k): the 2-adic fact is the definition of measured.
   df_form: 45 dfOf k (lateT k) = 24 X + 150 - D  (lin3w24_room.token_form, six_value, Yq_form, tok_div3).
   v_three: CrossFour (2^pK <= 5 w, lin3xv3_lsite.four_mode) gives pK + 4k + 27 <= 3v.
   chain_lands: 60/13 < R < 75/16 implies chainF <> None (lin3xw6b_land.land_top).  no_7516: R = 75/16 exactly is impossible.
   stop_cover7: lin3xw6_cover.stop_cover6 with GAP_four_chain replaced by GAP_four_high.
   The real-level checks are in lin3xw6b_real.
   No level cap, no number width. Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Open Scope Z_scope.
Definition GAP_four_high (k:nat) : Prop := let w:=(1021*256*1021*measured k (lastTurn k))%Z in (75*w<16*2^pK k /\ 4091*2^pK k<19208*w)%Z.
Lemma w_form k : let x:=Z.of_nat (lastTurn k) in
 1021*256*1021*measured k (lastTurn k)=(1479*lin3e83_law.cqK k*1021^(2*x+9))*2^(90+16*x).
Proof.
 intro x. unfold lin3e699_pin.measured,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (lastTurn k+2)) with (x+2) by (unfold x;lia).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+9) with (2*(x+2)+5) by ring. replace (90+16*x) with (16*(x+2)+58) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 5) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 58) by lia.
 assert (E1:1021^5=1021*1021*1021^3) by reflexivity. assert (E2:2^58=256*2^50) by reflexivity. rewrite E1,E2. ring.
Qed.
Lemma head_Y k : let q:=lastTurn k in let x:=Z.of_nat q in
 lin3e83_law.Yq k (lin3e368_origin.firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2)=(1479*lin3e83_law.cqK k*1021^(2*x+9))*2^(90+16*x).
Proof.
 intros q x. unfold lin3e83_law.Yq,lin3e368_origin.firstIndex,lin3e368_origin.origin. rewrite lin3e83_law.p2_pow.
 replace (Z.of_nat (S (S (3+2*(q+2)))+2-2)) with (2*x+9) by (unfold x;lia).
 replace (4*Z.of_nat (2*(18+4*q)+0+6)-6-8*(2*x+9)) with (90+16*x) by (unfold x;lia). reflexivity.
Qed.
Lemma no_7516 k : 16*2^pK k<>75*(1021*256*1021*measured k (lastTurn k)).
Proof.
 replace (75*(1021*256*1021*measured k (lastTurn k))) with (3*(25*(1021*256*1021*measured k (lastTurn k)))) by ring.
 apply lin3xw6b_core.no_three. unfold pK. lia.
Qed.
Section Level.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
Let q := lastTurn k.
Let x := Z.of_nat q.
Let c := 1479*lin3e83_law.cqK k*1021^(2*x+9).
Let v := 90+16*x.
Let a := 2^pK k.
Lemma c_ge : 1<=c.
Proof.
 unfold c,lin3e83_law.cqK,lin3e83_law.uK. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia).
 assert (1<=1021^(2*x+9)) by (change 1 with (1021^0);apply Z.pow_le_mono_r;unfold x;lia).
 assert (1<=1479*(87+30*4^Z.of_nat k)) by lia. pose proof (lin3xw6b_core.mle 1 (1479*(87+30*4^Z.of_nat k)) (1021^(2*x+9)) ltac:(lia) H1). lia.
Qed.
Lemma df_form : 45*lin3xv3_lwin.dfOf k (lateT k)=24*(16*(a*a*a*a))+150-lin3xw6b_core.DT a (c*2^v) (lin3e83_law.uK k).
Proof.
 unfold lateT. cbv zeta. fold q.
 set (i:=(lin3e368_origin.firstIndex false (18+4*q)+6)%nat). set (j:=(S (S (3+2*(q+2)))+2)%nat).
 assert (J:(2<=j)%nat) by (unfold j;lia).
 assert (E:lin3e92_inv.expOK i j) by (unfold lin3e92_inv.expOK,i,j,lin3e368_origin.firstIndex,lin3e368_origin.origin;lia).
 pose proof (head_Y k) as HY. cbv zeta in HY. fold q x i j in HY. fold c v in HY.
 set (t:=lin3e83_law.tokJ k i j).
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (lin3e108_end.KR_UKg (lin3e35_kap.PK k) ltac:(unfold lin3e35_kap.PK;lia)) as Kr. fold t in D3.
 set (T3:=lin3e108_end.UKg (lin3e35_kap.PK k)-lin3e92_inv.remT k i j).
 assert (Dt:(t-14)/3=T3) by (replace (t-14) with (T3*3) by (unfold T3;lia);apply Z.div_mul;lia).
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf. fold a in Tf.
 destruct (lin3e92_crossz.Yq_form k i j J E) as (z & Ez & _).
 rewrite Ez in Tf. replace (320*lin3e83_law.uK k+103+(5*z+2)) with ((64*lin3e83_law.uK k+21+z)*5) in Tf by ring.
 rewrite Z.div_mul in Tf by lia.
 pose proof (lin3w24_room.six_value k) as Sx. fold a in Sx.
 assert (T3e:T3*3=t-14) by (unfold T3;lia).
 unfold lin3xv3_lwin.dfOf. fold t. rewrite Dt. unfold lin3xw6b_core.DT,lin3xw6b_core.lowT.
 rewrite <-HY,Ez. lia.
Qed.
Lemma v_three : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> pK k+4*Z.of_nat k+27<=3*v.
Proof.
 intro St. destruct (lin3xv3_lsite.four_mode k q St) as (_ & M).
 pose proof (w_form k) as W. cbv zeta in W. fold q x in W. fold c v in W.
 replace (5*1021*256*1021*measured k q) with (5*(1021*256*1021*measured k q)) in M by ring. rewrite W in M.
 assert (X0:0<=x) by (unfold x;lia).
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. lia. }
 assert (B2:1021^(2*x+9)<=2^(20*x+90)).
 { replace (20*x+90) with (10*(2*x+9)) by ring. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (P1:0<1021^(2*x+9)) by (apply Z.pow_pos_nonneg;lia).
 assert (P2:0<lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;unfold v;lia).
 assert (B3:5*(c*2^v)<=2^13*2^(2*Z.of_nat k+5)*2^(20*x+90)*2^v).
 { unfold c. pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^(2*x+9)) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^(2*x+9)) (2^(20*x+90)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(20*x+90)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (5*(1479*lin3e83_law.cqK k*1021^(2*x+9))<=2^13*2^(2*Z.of_nat k+5)*2^(20*x+90)) by (change (2^13) with 8192;lia).
   replace (5*(1479*lin3e83_law.cqK k*1021^(2*x+9)*2^v)) with ((5*(1479*lin3e83_law.cqK k*1021^(2*x+9)))*2^v) by ring.
   apply lin3xw6b_core.mle;lia. }
 rewrite <-!Z.pow_add_r in B3 by (unfold v;lia).
 assert (2^pK k<=2^(13+(2*Z.of_nat k+5)+(20*x+90)+v)) by lia.
 apply Z.pow_le_mono_r_iff in H;[|lia|unfold v;lia].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). unfold v in *. lia.
Qed.
Theorem chain_lands : GAP_four_low k -> 16*a<75*(1021*256*1021*measured k (lastTurn k)) ->
 lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lateT k))<>None.
Proof.
 intros (H1 & H2) Hi. pose proof (pow_pos k) as A0.
 assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
 { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
   assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
   destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2 Yp;lia]. }
 pose proof (v_three St) as V3.
 pose proof (w_form k) as W. cbv zeta in W. fold q x in W. fold c v in W. fold q in H1,H2,Hi. rewrite W in H1,Hi.
 apply (lin3xw6b_land.land_top k K7 v c (lin3xv3_lwin.dfOf k (lateT k)));[unfold v,x;lia|exact c_ge|fold a in H1;lia|exact Hi|exact V3|exact df_form].
Qed.
End Level.
Local Open Scope nat_scope.
Theorem stop_cover7 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_high k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xw6_cover.stop_cover6 n0 z Kz Z1 P64 Rt) as C. cbv zeta in C. fold n k in C.
 destruct C as [C|[C|[(G & F)|C]]];[tauto|tauto| |tauto].
 right. right. left. pose proof G as (H1 & H2).
 destruct (Z.lt_trichotomy (16*2^pK k) (75*(1021*256*1021*measured k (lastTurn k)))) as [L|[E|L]].
 - exfalso. exact (chain_lands k ltac:(lia) G L F).
 - exfalso. exact (no_7516 k E).
 - split;[lia|exact H2].
Qed.
Theorem stop_cover7_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_high k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xw6_cover.stop_cover6_next n0 z Kz Z1 P64 Rt) as C. cbv zeta in C. fold n k in C.
 destruct C as [C|[C|[(G & F)|C]]];[tauto|tauto| |tauto].
 right. right. left. pose proof G as (H1 & H2).
 destruct (Z.lt_trichotomy (16*2^pK k) (75*(1021*256*1021*measured k (lastTurn k)))) as [L|[E|L]].
 - exfalso. exact (chain_lands k ltac:(lia) G L F).
 - exfalso. exact (no_7516 k E).
 - split;[lia|exact H2].
Qed.
