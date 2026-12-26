From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e83_law lin3e92_inv lin3v04_band lin3w59_read.
From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope Z_scope.
From L3 Require lin3e224_class lin3e525_relay lin3w60_band lin3v04_band lin3e699_guard lin3e699_bound lin3e699_space lin3e308_gate lin3e308_test lin3e308_factor lin3e134_tok lin3e368_origin lin3xu9_site lin3ya5_price lin3ya5_lift lin3e701_range lin3e35_kap lin3e787_stop lin3e699_pin.
From L3 Require lin3ya5_num lin3xw2_lift lin3xw2_room lin3e123_tg lin3e774_residue lin3e93_sweep lin3xw6b_cover lin3e92_crossz lin3xu9_site.
From L3 Require lin3xx5_rest lin3xx5_lift lin3xx5_core lin3xw2_num.
(* lin3xx5_num: THE ORDINARY ORIGIN'S STOP (pinch, fold, child): THE SHORT WORD IS DECIDED FOR EVERY LEVEL OF THE BAND.  a = 2^pK, Y = N4 measured k q.
   exactDrop k q : 11 a <= 75 Y and 5 Y < a (the band of the fourth merge's shorter child; lin3xw2_num.rungRange without the strips).
   drop_spec'    : MergeFour as in lin3xw2_num.drop_spec.
   drop_exact    : lin3xx5_lift.exactOK for the merge's deficit and the exact gap `produced`: lin3xx5_core.exact_core with
                   lin3xx5_rest.produced_form, the deficit's form, measured = 1479 cqK 1021^(2q+7) 2^(82+16q) and 2 pK <= 5 (82 + 16 q) (from the band).
   No level cap, no number width.  Not a statement that the machine never halts. *)
Local Notation N4 := (1021*256*1021).
Local Transparent pK lin3e35_kap.P0K.
Definition exactDrop k q : Prop := let Y:=N4*lin3e699_pin.measured k q in 11*2^pK k<=75*Y /\ 5*Y<2^pK k.
Lemma drop_choose' k q : exactDrop k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intros (Lo & Hi). pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as A0.
 unfold lin3e787_stop.chooseStop. cbv zeta. assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end. reflexivity.
Qed.
Theorem drop_spec' k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in exactDrop k q -> lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeFour.
Proof. intros K q H. rewrite <-(drop_choose' k q H). exact (lin3e787_stop.stop_exact k q K eq_refl). Qed.
Lemma def_alg a u z c : 3*c=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 15*c=lin3xx5_rest.Bp a*(5*z+2)-480*a-1280*u-292.
Proof. intro H. unfold lin3xx5_rest.Bp. lia. Qed.
Theorem drop_exact b k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in let j:=lin3e368_origin.firstIndex false (18+4*q)%nat in exactDrop k q ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (j+6) (2+S (S (3+2*(q+2))))) (lin3e222_pair.produced k j (3+2*(q+2))).
Proof.
 intros K q j H. pose proof (drop_spec' k K H) as Sp. fold q in Sp.
 pose proof (proj1 (lin3e699_bound.turn_spec k K)) as L. pose proof (lin3e699_space.mature_room k K) as MR.
 assert (Ej:j=(20+8*(q+2))%nat) by (unfold j,lin3e368_origin.firstIndex,lin3e368_origin.origin;lia). rewrite Ej in *. clear Ej j.
 set (d:=(3+2*(q+2))%nat) in *.
 pose proof Sp as (_ & M2 & E4 & En & _).
 assert (LE:lin3e224_class.largeExp k (20+8*(q+2)) d) by (apply lin3e525_relay.current_range;fold q in L;unfold d;lia).
 pose proof (lin3e308_test.four_valid _ _ _ LE (20+8*(q+2)+6)%nat (S (S d)) ltac:(lia)) as V.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(lia) LE) as (_ & _ & A6 & _).
 assert (U:lin3e308_gate.amount k (20+8*(q+2)) d=lin3e699_pin.measured k q) by apply lin3e699_guard.meter_formula. rewrite U in A6.
 assert (E:expOK (20+8*(q+2)+6) (2+S (S d))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 pose proof (lin3xx5_rest.produced_form k (20+8*(q+2)) d ltac:(lia) LE (proj1 M2) E4) as PF. cbv zeta in PF. rewrite U in PF.
 destruct (lin3v04_band.deficit_Y k (20+8*(q+2)+6) (2+S (S d)) ltac:(lia) ltac:(lia) E) as (z & Z0 & Zn & H3 & EX). cbv zeta in H3.
 change (Yq k (20+8*(q+2)+6) (2+S (S d))) with (lin3e308_gate.amount k (20+8*(q+2)+6) (S (S d))) in Z0. rewrite A6 in Z0.
 pose proof (def_alg _ _ _ _ H3) as Hc. rewrite <-Z0 in Hc.
 pose proof (lin3xu9_site.cross_room k _ _ ltac:(lia) E En) as Top.
 set (a:=2^pK k) in *. set (m:=lin3e699_pin.measured k q) in *.
 destruct H as (Lo & Hi). fold m a in Lo,Hi.
 pose proof (u_le k ltac:(lia)) as Hu. fold a in Hu.
 assert (Lo':11*a<75*(5*z+2)).
 { pose proof (lin3xw2_num.pow_three (pK k) ltac:(unfold pK;lia)) as M. fold a in M. rewrite <-Z0. clear - Lo M. assert (11*a<>75*(N4*m)) by (intro Q;apply M;clear - Q;lia). lia. }
 assert (Big2:1024<=a) by (pose proof (lin3xw2_num.scale_a k ltac:(lia));lia).
 assert (Bt:352*(16*(a*a*a*a))<15*lin3e701_range.deficit k (20+8*(q+2)+6) (2+S (S d))) by (exact (lin3ya5_num.edge_above a _ z _ Big2 Hu Zn H3 352 ltac:(lia) ltac:(clear - Lo';lia))).
 rewrite EX in Top. fold a in EX.
 pose proof (lin3ya5_lift.produced_sharp k (20+8*(q+2)) d ltac:(lia) M2 E4) as Wl.
 pose proof (lin3xx5_core.meas_form k q) as MF. cbv zeta in MF. fold m in MF.
 pose proof (lin3xw6b_cover.w_form k) as WF. cbv zeta in WF. fold q m in WF.
 assert (X0:0<=Z.of_nat q) by lia.
 assert (VB:=lin3xx5_core.v_band k (Z.of_nat q) (90+16*Z.of_nat q) ltac:(lia) X0 eq_refl ltac:(rewrite <-WF;fold a;lia)).
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)) as PB.
 assert (Sv:2*pK k/5<=82+16*Z.of_nat q) by (apply Z.div_le_upper_bound;[lia|];clear -VB PB K;lia).
 assert (M0:0<=m) by lia.
 assert (Ex:lin3e774_residue.scale (lin3e35_kap.PK k)=16*(a*a*a*a)) by exact EX.
 assert (Hm:m=2^(82+16*Z.of_nat q)*(1479*lin3e83_law.cqK k*1021^(2*Z.of_nat q+7))) by (rewrite MF;ring).
 assert (Od:=lin3xx5_core.odd_o k (2*Z.of_nat q+7) ltac:(clear;lia)).
 assert (Bd:352*lin3e774_residue.scale (lin3e35_kap.PK k)<15*lin3e701_range.deficit k (20+8*(q+2)+6) (2+S (S d))<=480*lin3e774_residue.scale (lin3e35_kap.PK k)).
 { rewrite Ex. clear -Bt Top. lia. }
 assert (S0:0<=82+16*Z.of_nat q) by (clear;lia).
 clearbody m. clear MF WF VB PB Top Bt Lo' Z0 H3 A6 U V LE L MR Sp En E4 M2.
 exact (lin3xx5_core.exact_core k b _ _ m _ _ K PF Hc Bd Wl Hm Od S0 Sv M0 Hi).
Qed.
