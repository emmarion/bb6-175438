From L3 Require Import c3_to_d28_climb c6_to_m1_ucert d40_to_r20_jumpc d44_to_e24_end_p1 e105_to_e707_train e16_to_e16_chk e26_to_e485_digits
 e27_to_xv8_fall e33_to_e115_p10 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor v20_to_xm9_room.
(* The late lean place, numbers, for every level.
   Y = Yq k i j is the amount behind a trail token t = tokJ k i j whose closing gap is 6 LpN PK. With a = 2^pK k, X = 4^PK = 16 a^4:
   df = 4 (t-14)/3 + 12 - 6 LpN PK is the room deficit of the lean place at the top depth K = PK-1.
   lateEdge (two linear tests on Y against a) gives every number premise of lin3xd2_trunc.e33_late:
   the window at contact level K-1, the parity, and a big closing gap 6 LpN K - 4 df + 12. *)
From L3 Require lin3s7_blk lin3e123_chk lin3e0_fastphi lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3e35_kap lin3e93_sweep lin3e9_unit.
Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp
 lin3d27_death lin3e24_coord lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Definition lateEdge (k:nat) (Y:Z) : Prop := 320320*Y<=69000*2^pK k /\ 3*2^pK k<=14*Y.

Lemma late_alg a u y w T : 1048576<=a -> 0<=u<=a -> 0<y -> 320320*y<=69000*a -> 3*a<=14*y ->
 320*u+103+y-4<=5*w<=320*u+103+y ->
 T=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+w ->
 8*(a*a*a*a)+a*a*a<=4*T-384*(a*a*a*a)-14<=20*(a*a*a*a).
Proof.
 intros A U Y H1 H2 W E.
 set (b:=a*a). set (c:=b*a). set (d:=c*a).
 assert (B:1048576*a<=b) by (unfold b;apply Z.mul_le_mono_nonneg_r;lia).
 assert (C:1048576*b<=c) by (unfold c;rewrite (Z.mul_comm b a);apply Z.mul_le_mono_nonneg_r;lia).
 assert (D:1048576*c<=d) by (unfold d;rewrite (Z.mul_comm c a);apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y1:320320*(y*c)<=69000*d) by (unfold d;replace (320320*(y*c)) with ((320320*y)*c) by ring;replace (69000*(c*a)) with ((69000*a)*c) by ring;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y2:3*d<=14*(y*c)) by (unfold d;replace (14*(y*c)) with ((14*y)*c) by ring;replace (3*(c*a)) with ((3*a)*c) by ring;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y3:0<=y*b<=c) by (unfold c;split;[apply Z.mul_nonneg_nonneg;lia|rewrite (Z.mul_comm b a);apply Z.mul_le_mono_nonneg_r;lia]).
 assert (Y4:0<=y*a<=b) by (unfold b;split;[apply Z.mul_nonneg_nonneg;lia|apply Z.mul_le_mono_nonneg_r;lia]).
 replace (a*a*a*a) with d in * by (unfold d,c,b;ring). replace (a*a*a) with c in * by (unfold c,b;ring).
 change (a*a) with b in E.
 replace (y*(1920*c+96*b-4*a)) with (1920*(y*c)+96*(y*b)-4*(y*a)) in E by ring.
 set (yc:=y*c) in *. set (yb:=y*b) in *. set (ya:=y*a) in *. clearbody yc yb ya d c b. lia.
Qed.

Lemma dsum_dgN w : (dsum (dg w)<=3*length w)%nat.
Proof. exact (lin3d14_kappa.dsum_dg_le w). Qed.
Lemma tthr_le P : Tthr P<=5*Z.of_nat P+2.
Proof.
 unfold Tthr,lin3d14_kappa.e,lin3d14_kappa.SW. pose proof (dsum_dgN (blk P (Lp P-1))) as H. rewrite blk_len in H. lia.
Qed.
Lemma kd_le n : (1<=n)%nat -> Kd n<=2*Z.of_N (LpN n)+2.
Proof. intro N. rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen n N). lia. Qed.
Lemma ukg_ge n : (1<=n)%nat -> 8*Z.of_N (LpN n)-5*Z.of_nat n-2<=UKg n.
Proof. exact (lin3e108_l1b.UKg_lo n). Qed.

Section Num.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Notation a := (2^pK k).
Lemma a_big : 1048576<=a /\ 64*pK k<=a.
Proof.
 pose proof (pK_big k ltac:(lia)) as P.
 split;[change 1048576 with (2^20);apply Z.pow_le_mono_r;lia|].
 replace (pK k) with (6+(pK k-6)) at 2 by lia. rewrite Z.pow_add_r by lia. change (2^6) with 64.
 assert (Q:pK k-20<=2^(pK k-20)) by (apply Z.lt_le_incl,Z.pow_gt_lin_r;lia).
 replace (pK k-6) with (14+(pK k-20)) by lia. rewrite Z.pow_add_r by lia. change (2^14) with 16384. lia.
Qed.
Lemma four_pow n : Z.of_nat n=2*pK k+0 -> 4^Z.of_nat n=a*a*a*a.
Proof.
 intro E. rewrite E. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia). rewrite <-!Z.pow_add_r by (unfold pK;lia). f_equal. ring.
Qed.
Lemma p4PK : p4 (PK k)=16*(a*a*a*a).
Proof. rewrite p4_eq. replace (Z.of_nat (PK k)) with (Z.of_nat (2+2*P0K k)) by (unfold PK;lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite (four_pow (2*P0K k)) by (unfold pK;lia). reflexivity. Qed.
Lemma p4P0 : p4 (P0K k)=a*a.
Proof. rewrite lin3e123_chk.p4_powz. rewrite <-Z.pow_add_r by (unfold pK;lia). f_equal. unfold pK. lia. Qed.
(* L_(PK-2) and L_(PK-1) *)
Lemma low_L : 3*Z.of_N (LpN (PK k-2))+1=4*(a*a*a*a).
Proof. rewrite <-(lin3e35_hcr.pow4_L (PK k-2)). replace (S (PK k-2)) with (1+2*P0K k)%nat by (unfold PK;lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite (four_pow (2*P0K k)) by (unfold pK;lia). reflexivity. Qed.
Lemma mid_L : 3*Z.of_N (LpN (PK k-1))+1=16*(a*a*a*a).
Proof. rewrite <-(lin3e35_hcr.pow4_L (PK k-1)). replace (S (PK k-1)) with (2+2*P0K k)%nat by (unfold PK;lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite (four_pow (2*P0K k)) by (unfold pK;lia). reflexivity. Qed.

Theorem late_window i j : (2<=j)%nat -> expOK i j -> lateEdge k (Yq k i j) ->
 let t:=tokJ k i j in let d:=(t-14)/3 in let K:=(PK k-1)%nat in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN K)-4*df+12 in
 3*d=t-14 /\
 Kd (K-1)+Tthr (K-1)<=df /\ df<=UKg (K-1) /\ Z.even (Kd (K-1)-df)=true /\
 (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
 6*p4 (PK k)<t /\ (3*df-12) mod 4=2.
Proof.
 intros J E (H1 & H2) t d K df g.
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr. split;[exact D|].
 pose proof a_big as (A1 & A2).
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf.
 assert (U:0<=uK k<=a).
 { pose proof (uK_l k ltac:(lia)) as Q1. pose proof (pK_l k) as Q2. pose proof (N2Z.is_nonneg (lK k)). lia. }
 set (y:=Yq k i j) in *. assert (Yp:0<y) by lia.
 pose proof (Z.div_mod (320*uK k+103+y) 5 ltac:(lia)) as Dv. pose proof (Z.mod_pos_bound (320*uK k+103+y) 5 ltac:(lia)) as Mv.
 set (w:=(320*uK k+103+y)/5) in *.
 pose proof (late_alg a (uK k) y w t A1 U Yp H1 H2 ltac:(clear - Dv Mv w y;lia) Tf) as Alg.
 pose proof (lin3w24_room.six_value k) as Six.
 pose proof low_L as L2. pose proof mid_L as L1.
 assert (E1:(K-1)%nat=(PK k-2)%nat) by (unfold K;(clear - Mv y; lia)). rewrite E1.
 assert (P1:(1<=PK k-2)%nat) by (unfold PK;pose proof (pK_big k ltac:(clear - K7 Mv y;lia));unfold pK in *;(clear - E1 H K K7 Mv y;lia)).
 assert (Pn:Z.of_nat (PK k-2)=2*pK k) by (unfold PK,pK;lia).
 pose proof (kd_le _ P1) as Kl. pose proof (tthr_le (PK k-2)) as Tl. pose proof (ukg_ge _ P1) as Ul.
 destruct (Kd_mod4 (PK k-2)) as (x & Kx).
 rewrite p4PK,p4P0.
 assert (B:a*a<=a*a*a*a /\ a<=a*a /\ a*a<=a*a*a).
 { repeat split;[|apply Z.le_mul_diag_r;(clear - A1; lia)|apply Z.le_mul_diag_r;[|(clear - A1; lia)]];(first [clear - D Six; nia | clear - D; nia | nia]). }
 change (LpN K) with (LpN (PK k-1)) in g.
 assert (Dg:df=4*d+12-Z.of_N (L6K k)) by reflexivity. assert (Gg:g=6*Z.of_N (LpN (PK k-1))-4*df+12) by reflexivity.
 clearbody g df. clear Tf.
 set (a4:=a*a*a*a) in *. set (a3:=a*a*a) in *. set (a2:=a*a) in *. clearbody a4 a3 a2 w y t.
 assert (Ev:exists L v,Z.of_N (L6K k)=6*L /\ L=2*v+1).
 { exists (Z.of_N (LpN (PK k))). replace (PK k) with (S (PK k-1)) by (clear - Dv E1 K Mv P1 Pn;lia). exists (2*Z.of_N (LpN (PK k-1))).
   rewrite N2Z.inj_mul,lin3e0_fastphi.LpF_eq,lin3s7_blk.LpN_S. split;[reflexivity|lia]. }
 destruct Ev as (L & v & EL & EV). rewrite EL in *.
 split;[lia|]. split;[lia|].
 split. { apply Z.even_spec. exists (2*x-2*d-6+3*L). clear - Dg E1 EV K Kx Mv P1 Six d;lia. }
 split;[(clear - A1 Alg B D Dg Dv E1 EL EV K L1 L2 Mv P1 Six d;lia)|]. split;[lia|]. split.
 { assert (Q:exists l,Z.of_N (LpN (PK k-1))=2*l+1).
   { replace (PK k-1)%nat with (S (PK k-2)) by (clear - E1 EV K Mv P1 Six;lia). exists (2*Z.of_N (LpN (PK k-2))). rewrite lin3s7_blk.LpN_S. lia. }
   destruct Q as (l & Ql). rewrite Gg,Ql. replace (6*(2*l+1)-4*df+12) with (2+(3*l+4-df)*4) by ring. rewrite Z.mod_add by lia. reflexivity. }
 split;[(clear - A1 Alg B D Dv E1 EV K L1 L2 Mv P1 Six d;lia)|]. replace (3*df-12) with (2+(3*d-9*v+1)*4) by (clear - Dg Dv E1 EV K Mv P1 Pn Six d;lia). rewrite Z.mod_add by lia. reflexivity.
Qed.
End Num.
