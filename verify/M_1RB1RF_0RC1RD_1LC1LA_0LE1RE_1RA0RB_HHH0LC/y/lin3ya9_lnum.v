From L3 Require lin3s7_blk lin3e123_chk lin3e35_hcr lin3m2_rcfg lin3e108_l1b lin3e0_fastphi lin3e92_crossz lin3w24_room lin3e108_end lin3s6_kd lin3e35_cst lin3k_phi lin3d16_comp lin3d14_kappa lin3d27_death lin3e24_coord.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit.
From Coq Require Import List.
From L3 Require lin3xe0_num lin3xv3_lwin lin3xw6_chain lin3e707_token lin3w24_room.
(* lin3ya9_lnum: THE LATE WINDOWS OF DEPTH e <= 4 BY LINEAR TESTS, level a variable (twin of lin3xe0_num.late_window, which is e = 0).
   Y = Yq k i j, a = 2^pK k, V = 1664 a - 7680 Y (V = 0 at R = 60/13).  lateEdgeE k e Y : 129 a <= 16 * 4^e * V <= 511 a and V <= 23 a.
   late_edge_win : then lin3xv3_lwin.lateWin k e (tokJ k i j).  win_nest : a late window of depth e is the nested window with the one step e + 1 (lin3xw6_chain.nestW k (S e) []).
   The bands of e and e + 1 are 129/16 .. 511/16 and 129/64 .. 511/64 of a / 4^e: they leave a sliver of 1/64 each at the common end.  Numbers only. *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lateEdgeE (k e:nat) (Y:Z) : Prop := let a:=2^pK k in
 129*a+16*4^Z.of_nat e*7680*Y<=16*4^Z.of_nat e*1664*a /\ 16*4^Z.of_nat e*1664*a<=511*a+16*4^Z.of_nat e*7680*Y /\ 1641*a<=7680*Y.
Lemma edge_alg E a u y w T L : 0<=L<=2*a -> 1048576<=a -> 0<=u<=a -> 0<y -> E=1 \/ E=4 \/ E=16 \/ E=64 \/ E=256 ->
 129*a+16*E*7680*y<=16*E*1664*a -> 16*E*1664*a<=511*a+16*E*7680*y -> 1641*a<=7680*y ->
 320*u+103+y-4<=5*w<=320*u+103+y ->
 T=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+w ->
 let V:=4*T-384*(a*a*a*a)-14 in
 8*(a*a*a*a)+E*(15*L+40)<=E*V /\ E*V+E*(15*L+40)<=32*(a*a*a*a) /\ 2*(a*a)+100<=V /\ V+a*a<=24*(a*a*a*a) /\ 8*E*(a*a)+100*E<=a*a*a*a.
Proof.
 intros L0 A U Y EE H1 H2 H3 W ET V.
 set (b:=a*a). set (c:=b*a). set (d:=c*a).
 assert (B:1048576*a<=b) by (unfold b;apply Z.mul_le_mono_nonneg_r;lia).
 assert (C:1048576*b<=c) by (unfold c;rewrite (Z.mul_comm b a);apply Z.mul_le_mono_nonneg_r;lia).
 assert (D:1048576*c<=d) by (unfold d;rewrite (Z.mul_comm c a);apply Z.mul_le_mono_nonneg_r;lia).
 assert (Yl:4*y<=a) by (destruct EE as [->|[->|[->|[->| ->]]]];lia).
 assert (Y1:16*E*7680*(y*c)+129*d<=16*E*1664*d) by (unfold d;replace (16*E*7680*(y*c)+129*(c*a)) with ((129*a+16*E*7680*y)*c) by ring;replace (16*E*1664*(c*a)) with ((16*E*1664*a)*c) by ring;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y2:16*E*1664*d<=16*E*7680*(y*c)+511*d) by (unfold d;replace (16*E*7680*(y*c)+511*(c*a)) with ((511*a+16*E*7680*y)*c) by ring;replace (16*E*1664*(c*a)) with ((16*E*1664*a)*c) by ring;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y5:1641*d<=7680*(y*c)) by (unfold d;replace (7680*(y*c)) with ((7680*y)*c) by ring;replace (1641*(c*a)) with ((1641*a)*c) by ring;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y3:0<=y*b /\ 4*(y*b)<=c) by (unfold c;split;[apply Z.mul_nonneg_nonneg;lia|replace (4*(y*b)) with ((4*y)*b) by ring;rewrite (Z.mul_comm b a);apply Z.mul_le_mono_nonneg_r;lia]).
 assert (Y4:0<=y*a<=b) by (unfold b;split;[apply Z.mul_nonneg_nonneg;lia|apply Z.mul_le_mono_nonneg_r;lia]).
 unfold V. replace (a*a*a*a) with d in * by (unfold d,c,b;ring). replace (a*a*a) with c in * by (unfold c,b;ring).
 change (a*a) with b in ET.
 replace (y*(1920*c+96*b-4*a)) with (1920*(y*c)+96*(y*b)-4*(y*a)) in ET by ring.
 set (yc:=y*c) in *. set (yb:=y*b) in *. set (ya:=y*a) in *. clearbody yc yb ya d c b. clear V H1 H2 H3.
 destruct EE as [->|[->|[->|[->| ->]]]];repeat split;lia.
Qed.
Section Num.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
Notation a := (2^pK k).
Theorem late_edge_win i j e : (e<=4)%nat -> (2<=j)%nat -> expOK i j -> lateEdgeE k e (Yq k i j) -> lin3xv3_lwin.lateWin k e (tokJ k i j).
Proof.
 intros E4 J Ex (H1 & H2 & H3). unfold lin3xv3_lwin.lateWin,lin3xv3_lwin.dfOf. set (t:=tokJ k i j). set (d:=(t-14)/3). set (L:=(PK k-2-e)%nat). cbv zeta.
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J Ex) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr.
 pose proof (lin3xe0_num.a_big k K7) as (A1 & A2).
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf.
 assert (U:0<=uK k<=a).
 { pose proof (uK_l k ltac:(lia)) as Q1. pose proof (pK_l k) as Q2. pose proof (N2Z.is_nonneg (lK k)). lia. }
 set (y:=Yq k i j) in *. assert (Yp:0<y) by lia.
 pose proof (Z.div_mod (320*uK k+103+y) 5 ltac:(lia)) as Dv. pose proof (Z.mod_pos_bound (320*uK k+103+y) 5 ltac:(lia)) as Mv.
 set (w:=(320*uK k+103+y)/5) in *.
 assert (PKe:(PK k=2*P0K k+2)%nat) by reflexivity.
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 assert (P0a:4*Z.of_nat (P0K k)+100<=a) by (clear - A1 A2;unfold pK in *;lia).
 assert (L1:(1<=L)%nat) by (unfold L;lia). assert (Lb:0<=Z.of_nat L<=2*a) by (unfold L;lia).
 assert (EE:4^Z.of_nat e=1 \/ 4^Z.of_nat e=4 \/ 4^Z.of_nat e=16 \/ 4^Z.of_nat e=64 \/ 4^Z.of_nat e=256).
 { destruct e as [|[|[|[|[|e]]]]];[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity|right;right;right;left;reflexivity|right;right;right;right;reflexivity|exfalso;clear - E4;lia]. }
 pose proof (edge_alg _ a (uK k) y w t (Z.of_nat L) Lb A1 U Yp EE H1 H2 H3 ltac:(lia) Tf) as Alg. cbv zeta in Alg.
 pose proof (lin3w24_room.six_value k) as Six.
 assert (Q:4^Z.of_nat e*(3*Z.of_N (LpN L)+1)=4*(a*a*a*a)).
 { rewrite <-(lin3xe0_num.low_L k K7),<-!lin3e35_hcr.pow4_L,<-Z.pow_add_r by lia. f_equal. unfold L. lia. }
 pose proof (lin3xe0_num.mid_L k K7) as M1.
 pose proof (lin3xe0_num.kd_le _ L1) as Kl. pose proof (lin3xe0_num.tthr_le L) as Tl. pose proof (lin3xe0_num.ukg_ge _ L1) as Ul.
 rewrite (lin3xe0_num.p4P0 k K7).
 assert (V3:3*(4*d+12-Z.of_N (L6K k))=4*t-384*(a*a*a*a)-14) by (clear - Six D;lia).
 set (V:=4*d+12-Z.of_N (L6K k)) in *. clearbody V d t w. set (F:=4^Z.of_nat e) in *. clearbody F.
 assert (A20:0<=a*a) by (apply Z.mul_nonneg_nonneg;clear - A1;lia).
 set (a4:=a*a*a*a) in *. set (a2:=a*a) in *. clearbody a4 a2. destruct Alg as (G1 & G2 & G3 & G4 & G5).
 rewrite <-V3 in *. set (la:=Z.of_N (LpN L)) in *. clearbody la.
 split;[clear - Big E4;lia|]. split;[split|split].
 - destruct EE as [->|[->|[->|[->| ->]]]];lia.
 - destruct EE as [->|[->|[->|[->| ->]]]];lia.
 - lia.
 - lia.
Qed.
Theorem win_nest e t : lin3xv3_lwin.lateWin k e t -> lin3xw6_chain.nestW k (S e) [] t.
Proof.
 intros (E0 & W1 & W2 & W3). unfold lin3xw6_chain.nestW. cbn [lin3xw6_chain.chainW]. cbv zeta.
 assert (PKe:(PK k=2*P0K k+2)%nat) by reflexivity. replace (PK k-1-S e)%nat with (PK k-2-e)%nat by lia.
 set (df:=lin3xv3_lwin.dfOf k t) in *. pose proof (lin3xe0_num.p4P0 k K7) as P. pose proof (lin3xe0_num.a_big k K7) as (A & _).
 assert (P1:0<p4 (P0K k)) by (rewrite P;apply Z.mul_pos_pos;lia).
 split;[lia|]. split;[lia|]. split;[lia|]. split;[exact W1|]. split;[|split;[exact W2|lia]].
 lia.
Qed.
Theorem late_edge_nest i j e : (e<=4)%nat -> (2<=j)%nat -> expOK i j -> lateEdgeE k e (Yq k i j) -> lin3xw6_chain.nestW k (S e) [] (tokJ k i j).
Proof. intros E4 J Ex H. exact (win_nest e _ (late_edge_win i j e E4 J Ex H)). Qed.
End Num.
