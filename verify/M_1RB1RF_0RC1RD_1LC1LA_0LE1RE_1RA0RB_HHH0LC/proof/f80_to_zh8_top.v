(* 1 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf
 e478_to_e478_gen e556_to_i44_tape e623_to_w03_size e724_to_xv5_poly f80_to_xv9_deep lin3xt6_route v06_to_x47_face e242_to_f44_endv e445_to_i49_final
 e573_to_e601_four e38_to_e239_charge e122_to_i44_rear.
From L3 Require lin3e221_loop lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zh8_top.
(* Every kind of level crosses the contact in the same way. The head digit
   of the register is the only difference, 0 on a child and 1 otherwise. *)
Import List lin3b2_rle lin3e227_upper lin3e525_tick lin3e714_reserve lin3e93_sweep lin3e20_zone lin3e572_start lin3e299_loose lin3f27_link.
Local Opaque lin3e93_sweep.p4 tollL.
(* Every contact has five saved gaps, a pair and a loose last word. *)
Import lin3v23_word lin3f23_read.
(* The register in front of a contact of size D, with a width from lo to hi, and the same register behind it, in front of the suffix.
   Its size there is 7*D+24 to 7*D+26 more than the width, according to the front and the head digit. *)
Definition before c D lo hi s := exists fr w,lo<=w<=hi /\ standsAt (lin3f80_f55_rows.head c) D fr w s.
Definition past c D lo hi s := exists y b,lo+7*D+24<=y<=hi+7*D+26 /\ sized (PEof (Pnx D)) KE (lin3f80_f55_rows.head c) y b s.
Lemma past_wider c D lo hi lo' hi' s : lo'<=lo -> hi<=hi' -> past c D lo hi s -> past c D lo' hi' s.
Proof. intros L H (y & b & Y & M). exists y,b. split;[lia|exact M]. Qed.
Theorem cross_contact c D w lo hi s T : lin3i13_top.holdAt D w -> 3*D+4<=2*lo -> hi<=13*D -> before c D lo hi s ->
 lin3f79_base.reads_to s (den (runsZ D w T) 0inf) (den T 0inf) (past c D lo hi).
Proof.
 set (C:=Pnx D). intros (u & gs & y & x & -> & Len & Tg & Fee & Pb & Reg & Rb & Band) Wlo Whi (fr & w0 & Q & H). unfold past. fold C.
 assert (A:lin3f80_f55_rows.head c<=1) by (destruct c;cbn;lia). set (a:=lin3f80_f55_rows.head c) in *. clearbody a.
 assert (L:128<=D) by (pose proof (proj1 (proj1 Reg)) as Low;change (N.to_nat 976<=D) in Low;lia).
 assert (Hi1:w0+3*D+20<=lin3e714_train.limit D) by (pose proof (lin3v05_end.limit_lin D 2 ltac:(lia));lia).
 assert (Hi2:w0+3*D+C+28<=lin3e714_train.limit C) by (pose proof (lin3v05_end.limit_lin C 1 ltac:(unfold C,Pnx;lia));unfold C,Pnx in *;lia).
 pose proof (Nat.Div0.mul_div_le D 8). pose proof (Nat.Div0.mul_div_le (2*D+6) 8). pose proof (Nat.Div0.mul_div_le C 8). assert (EC:C=4*D+8) by reflexivity.
 fold C in Band. set (g:=Z.to_N (u-tollL C)) in *. destruct Fee as (Fee & Ry). change (p4 D<=Z.of_N y<=p4 (2*D+6))%Z in Fee.
 destruct (saved_unit fr a D (2*D+6) w0 gs y s A ltac:(lia) ltac:(rewrite length_app,Len;cbn [length];lia) ltac:(rewrite length_app,Len;cbn [length];lia)
   (lin3f16_older.tagged_ranged _ _ Tg) ltac:(pose proof (p4_nonneg (2*D+6));lia) H) as (e1 & Run1 & M1).
 rewrite length_app,Len,Ry in M1. cbn [length] in M1. set (f1:=behindTrain fr) in *. set (w1:=w0+(5+1+D)+2) in *.
 assert (Paid:paid (rowOf f1 1) D x 3) by (rewrite <-Rb;exact (price_paid (rowOf f1 1) D x L (proj1 (proj2 Reg)) Pb ltac:(unfold f1;destruct fr;discriminate))).
 destruct (older_word f1 a (Z.of_nat (2*D+6)) (Z.of_nat C) D (2*D+6) w1 1 e1 x 3 A ltac:(lia) ltac:(lia) L ltac:(lia) ltac:(unfold w1,f1;destruct fr;cbn [behindTrain lag] in *;lia) ltac:(tauto) Paid
   (fun k h e z E=>lin3e714_reserve.next_size (2*D+6) C k h e 2 z ltac:(lia) ltac:(unfold w1 in E;lia)) M1) as (e2 & Run2 & M2).
 replace (behindWord f1) with F1 in M2 by (unfold f1;destruct fr;reflexivity). set (w2:=w1+wordGrowth f1 1 D) in *.
 assert (W2:w0+3*D+13<=w2<=w0+3*D+14) by (unfold w2,w1,f1,wordGrowth;clear;destruct fr;cbn [behindTrain];lia).
 destruct (saved_unit F1 a C (PEof C) w2 [] g e2 A ltac:(unfold PEof;lia) ltac:(unfold PEof;cbn [app length];lia) ltac:(cbn [app length];lia)
   (Forall_nil _) ltac:(destruct Band as (B1 & B2);pose proof (p4_nonneg (PEof C));lia) (ex_intro _ 3 (conj (fun _=>eq_refl) M2))) as (e3 & Run3 & M3).
 unfold singleton,loose. cbn [runsZ]. change (runsB (Pnx D) None T) with T. rewrite lin3e718_object.view_unit.
 refine (lin3f79_base.reads_then _ _ _ _ _ _ _ Run1 _). rewrite lin3h97_link.frozen_view. refine (lin3f79_base.reads_then _ _ _ _ _ _ _ Run2 _).
 fold C. change (6*lin3b1_jump.LpN C)%N with (sixGap C). fold g. rewrite lin3e718_object.view_unit. do 2 eexists. exists e3. split;[exact Run3|]. split;[reflexivity|].
 do 2 eexists. split;[|exact M3]. cbn [behindTrain lag app length]. lia.
Qed.
(* Whatever brings the register in front of a contact row brings it over that row. *)
Import lin3xt6_route.
Theorem over_row {c m D w lo hi R src} : lin3i13_top.holdAt D w -> 3*D+4<=2*lo -> hi<=13*D ->
 reaches c m (before c D lo hi) (den (runsZ D w R)) src -> reaches c m (past c D lo hi) (den R) src.
Proof.
 intros Hold Lo Hi. exact (reaches_step _ _ _ _ _ _ _ (fun s=>cross_contact c D w lo hi s R Hold Lo Hi)).
Qed.
(* If nothing stands between the last visit and the contact row, the route itself brings it there. *)
Lemma leaves_before c m w s : leavesAt c m w s -> before c (lin3e223_place.upperP (S m+2)) (w+1) (w+2) s.
Proof.
 intros (fr & v & W & b & Full & M). exists fr,v. split;[lia|]. exists b. split;[exact Full|].
 exact (to_size _ _ _ _ _ _ _ (entry_size m) M).
Qed.
(* A pinch, a fold and a line are then at the rear. Their register dies at
   the left end and leaves the suffix on which level n+4 starts, and that
   level goes to its tenth visit. The row behind the register belongs to the
   level before. For n = 0 that is level three. *)
Theorem next_tenth n lo hi R src : let k:=pred (lin3e221_loop.level n) in let T:=lin3e38_lvl.PL k (S n) in
 2*T<=lo -> hi<=13*T -> lin3e626_kind.tailAt (lin3f49_tail.behindRow k T) R -> reaches true n (past true T lo hi) (den R) src ->
 exists dst,src -[lin3r_rules.tm]->+ dst /\ lin3e623_top.tenth false n (lin3f49_tail.tailWidth n) dst.
Proof.
 intros k T Lo Hi (s & p & Sf & Tp) (mid & Run & At).
 assert (Rear:lin3v11_rear.rear n mid).
 { exists s,p,R,(PEof (Pnx T)). split;[exact Sf|].
   refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ At). intros x (y & b & Y & M). exists y,b. split;[|exact M].
   apply (proj2 (lin3v05_end.end_facts n p Tp)). fold k T. lia. }
 destruct (lin3v11_rear.enter _ _ Rear) as (start & Go & v & Next). destruct (lin3f49_tail.history_v _ v start Next) as (dst & Down & Done).
 exists dst. exact (conj (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Go Down)) Done).
Qed.
End lin3zh8_top.
