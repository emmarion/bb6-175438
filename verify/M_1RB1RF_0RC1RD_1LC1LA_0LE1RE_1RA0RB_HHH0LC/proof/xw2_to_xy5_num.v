(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e126_to_e402_gate
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e227_to_e610_mature e232_to_e493_land
 e252_to_e391_range e259_to_i38_budget e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e36_to_e78_old e395_to_e761_measure e39_to_w08_pow
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e610_to_h07_all e708_to_x04_series e714_to_x04_gap
 e741_to_v11_wordall e74_to_e196_spill e774_to_xf2_cut e775_to_xu2_fall e82_to_e456_cap e83_to_e89_tokj e84_to_zq_form e89_to_e701_range
 e92_to_e509_factor ex4_to_xv5_root f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows h92_to_x75_band h94_to_x28_fser
 i05_to_w59_pinchs i47_to_v14_pinchs m1_to_m2_reent v04_band_to_bsite v07_to_xb8_zeron v08_to_xs8_ladmarg v14_to_v15_turn v16_to_xt6_lser
 v18_to_w43_level w45_to_w59_tail w60_to_xp0_stop w60_to_xu9_line x48_to_xt6_reg xd9_to_xv3_route xi2_to_xt2_prod xp0_to_xt6_three xq3_to_ya4_car3
 xu9_to_xw6_site xu9_to_ya5_route xv3_to_ya5_walk xw2_to_xw2_room xw2_to_xx5_core.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xw2_num.
(* three facts on the sizes: 2^pK >= 2^20, the scale against PK, no power of two is divisible by 3. *)
Import lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard lin3e92_inv lin3e308_factor
 lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Yq lin3e137_cnt.cntA lastTurn.
Lemma scale_a ka : (3<=ka)%nat -> 1048576<=2^pK ka.
Proof. intro K. change 1048576 with (2^20). apply Z.pow_le_mono_r;[lia|]. pose proof (lin3e134_tok.p_big ka K). lia. Qed.
Lemma scale_P ka : (3<=ka)%nat -> 1000000*Z.of_nat (lin3e35_kap.PK ka)<=lin3e774_residue.scale (lin3e35_kap.PK ka).
Proof.
 intro K. unfold lin3e774_residue.scale. pose proof (lin3e134_tok.p_big ka K) as Pb.
 assert (Big:(100<=lin3e35_kap.PK ka)%nat) by (unfold lin3e35_kap.PK;unfold pK,lin3e35_kap.P0K in *;lia).
 pose proof (lin3e123_tg.pow4_grow (lin3e35_kap.PK ka) ltac:(lia)) as Gw. rewrite lin3e93_sweep.p4_eq in Gw. set (P:=Z.of_nat (lin3e35_kap.PK ka)) in *. assert (P0:0<=P) by (unfold P;lia). clearbody P.
 assert (F:(P+2)*1<=(P+2)^4).
 { replace ((P+2)^4) with ((P+2)*((P+2)*(P+2)*(P+2))) by ring. apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
 change (2^43) with 8796093022208 in Gw. lia.
Qed.
Local Opaque pK lin3e35_kap.P0K.
Lemma pow_three p : 0<=p -> 2^p mod 3<>0.
Proof.
 intro H. assert (E:2^p mod 3=1 \/ 2^p mod 3=2); [|clear - E;lia].
 revert p H. apply natlike_ind;[left;reflexivity|]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx.
 rewrite Z.mul_mod by discriminate. destruct IH as [-> | ->];[right|left];reflexivity.
Qed.
End lin3xw2_num.

Module lin3ya5_num.
(* The upper edge of the number test of the fourth merge's shorter child (the band is lin3xx5_num.exactDrop). *)
Import lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard lin3e92_inv lin3e308_factor
 lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lastTurn.
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1024<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Lemma edge_above T : 0<=T -> T*a<2400*Y -> T*(16*(a*a*a*a))<15*A.
Proof.
 intros HT H. destruct (lin3w60_band.sw_pos a u z A Ha Hu Hz HA) as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(T*a+1)<=a*a*a*(2400*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(T*a+1)) with (T*(a*a*a*a)+a*a*a) in H1 by ring.
 replace (a*a*a*(2400*Y)) with (2400*(a*a*a*Y)) in H1 by ring.
 replace (T*(16*(a*a*a*a))) with (16*(T*(a*a*a*a))) by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=T*(a*a*a*a)) in *. set (d3:=a*a*a) in *. lia.
Qed.
End Edges.
End lin3ya5_num.

Module lin3xx5_num.
(* The ordinary origin's stop (pinch, fold, child): the short word is decided for every level of the band.  a = 2^pK, Y = N4 measured k q.
   exactDrop k q : 11 a <= 75 Y and 5 Y < a (the band of the fourth merge's shorter child; no strips).
   drop_spec'    : the stop is MergeFour.
   drop_exact    : lin3xx5_lift.exactOK for the merge's deficit and the exact gap `produced`: lin3xx5_core.exact_core with
                   lin3xx5_rest.produced_form, the deficit's form, measured = 1479 cqK 1021^(2q+7) 2^(82+16q) and 2 pK <= 5 (82 + 16 q) (from the band). *)
Import lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard lin3e92_inv lin3e308_factor
 lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Local Opaque Yq lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn.
Definition exactDrop k q : Prop := let Y:=N4*lin3e699_pin.measured k q in 11*2^pK k<=75*Y /\ 5*Y<2^pK k.
Lemma drop_choose' k q : exactDrop k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intros (Lo & Hi). pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as A0.
 unfold lin3e787_stop.chooseStop. cbv zeta. assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end. reflexivity.
Qed.
Theorem drop_spec' k : (6<=k)%nat -> let q:=lin3e699_guard.lastTurn k in exactDrop k q -> lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeFour.
Proof. intros K q H. rewrite <-(drop_choose' k q H). exact (lin3e787_stop.stop_exact k q K eq_refl). Qed.
Lemma def_alg a u z c : 3*c=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 15*c=lin3xx5_rest.Bp a*(5*z+2)-480*a-1280*u-292.
Proof. intro H. unfold lin3xx5_rest.Bp. lia. Qed.
Theorem drop_exact b k : (6<=k)%nat -> let q:=lin3e699_guard.lastTurn k in let j:=lin3e368_origin.firstIndex false (18+4*q)%nat in exactDrop k q ->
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
 assert (Big2:1024<=a) by (pose proof (lin3xw2_num.scale_a k ltac:(clear - K;lia));(clear - H Hi Lo a m q;lia)).
 assert (Bt:352*(16*(a*a*a*a))<15*lin3e701_range.deficit k (20+8*(q+2)+6) (2+S (S d))) by (exact (lin3ya5_num.edge_above a _ z _ Big2 Hu Zn H3 352 ltac:(lia) ltac:(clear - Lo';lia))).
 rewrite EX in Top. fold a in EX.
 pose proof (lin3ya5_lift.produced_sharp k (20+8*(q+2)) d ltac:(lia) M2 E4) as Wl.
 pose proof (lin3xx5_core.meas_form k q) as MF. cbv zeta in MF. fold m in MF.
 pose proof (lin3xx5_core.w_form k) as WF. cbv zeta in WF. fold q m in WF.
 assert (X0:0<=Z.of_nat q) by (clear - q; lia).
 assert (VB:=lin3xx5_core.v_band k (Z.of_nat q) (90+16*Z.of_nat q) ltac:((clear - K; lia)) X0 eq_refl ltac:(rewrite <-WF;fold a;(clear - Big2 Lo' MF Z0 a m q; lia))).
 pose proof (lin3e92_crossz.pK_big k ltac:(clear - K;lia)) as PB.
 assert (Sv:2*pK k/5<=82+16*Z.of_nat q) by (apply Z.div_le_upper_bound;[(clear; lia)|];clear -VB PB K;(clear - K PB VB q; lia)).
 assert (M0:0<=m) by (clear - Big2 EX H3 Hc K Lo' MF PB PF VB Z0 a d m q; lia).
 assert (Ex:lin3e774_residue.scale (lin3e35_kap.PK k)=16*(a*a*a*a)) by exact EX.
 assert (Hm:m=2^(82+16*Z.of_nat q)*(1479*lin3e83_law.cqK k*1021^(2*Z.of_nat q+7))) by (rewrite MF;ring).
 assert (Od:=lin3xx5_core.odd_o k (2*Z.of_nat q+7) ltac:(clear;lia)).
 assert (Bd:352*lin3e774_residue.scale (lin3e35_kap.PK k)<15*lin3e701_range.deficit k (20+8*(q+2)+6) (2+S (S d))<=480*lin3e774_residue.scale (lin3e35_kap.PK k)).
 { rewrite Ex. clear -Bt Top. lia. }
 assert (S0:0<=82+16*Z.of_nat q) by (clear;lia).
 clearbody m. clear MF WF VB PB Top Bt Lo' Z0 H3 A6 U V LE L MR Sp En E4 M2.
 exact (lin3xx5_core.exact_core k b _ _ m _ _ K PF Hc Bd Wl Hm Od S0 Sv M0 Hi).
Qed.
End lin3xx5_num.

Module lin3ya5_site.
(* The site law of MergeFour with the shorter child, any origin of the pairs, any rear, any number of dropped markers (0 or 1 here).
   From the fourth arrival to the trail: hidden token v, markers vs, a gap g, the shorter child's word paid from side b, then the older frozen word with a payable gap G0, then the rear.
   quad_tail : from the arrival of pair four;  quad_line : from the line's shift;  quad_pair : from the pair site of pinch, fold and child. The trail and its series are those of lin3x07_fser.series_liftO (h = k + 4, t = S (S d)). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop
 lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap
 lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e700_cross lin3e221_blocks
 lin3e223_cycle.
Local Open Scope nat_scope.
Local Notation produced := lin3e222_pair.produced.
Local Notation rearAnym := lin3xx5_quad.rearAnym.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Definition quadBandO b n o Q : Prop :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 lin3xx5_lift.exactOK ka b (lin3e701_range.deficit ka (j+6) (2+S (S d))) (produced ka j d).
(* What the site leaves: everything the reading asks. *)
Definition quadTail o n Fb b h a t (O:list run) c : Prop := let ka:=level n in
 exists v vs g p rest G0 Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  rearAnym ka b vs g p rest Rt (olderRuns ka G0 O) /\ lin3f15_child.rearPrice ka G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  tailAtO o n (Lres (S n) Fb) h a t v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Theorem quad_tail o n Fb b Q (Rr:list run) :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeFour -> quadBandO b n o Q -> lin3e448_cross.arrival_data ka (j+6) (S (S d)) ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge ka (j+6) (S (S d)) (produced ka j d) (restAt ka o (cntA (S n) o) h (Lres (S n) Fb)) (den Rr 0inf) -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\ rearAnym ka b vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Room2 F Test Band Data.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 pose proof (index_line o Q) as Id.
 pose proof Test as (_ & M2 & E4 & En & NoPay).
 pose proof (lin3v20_tail4.large_line o n Q L) as Lg. fold ka j d in Lg.
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V0.
 assert (V2:valOKh ka (j+6) (2+S (S d))) by (apply V0;clear;lia).
 destruct (lin3x07_fser.series_liftO o n Q (L6K ka) L Room2 En NoPay V2 (N.le_refl _))
  as ((_ & _ & _ & Ei) & (A4 & X & Ex & P2)).
 cbv zeta in Ei,A4,X,Ex,P2. fold ka k j d in Ei,A4,X,Ex,P2. fold h in Ei,A4,X,Ex,P2. fold a in Ei,A4,X,Ex,P2.
 assert (Ea:a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - A4 Ei H K L' Og X j ka;lia. }
 set (left:=restAt ka o (cntA (S n) o) h (Lres (S n) Fb)) in *.
 assert (Wu:(150*Z.of_nat (produced ka j d)<=40961*(lin3e774_residue.scale (PK ka)*lin3e774_residue.scale (PK ka)))%Z).
 { apply (lin3xw2_lift.produced_upper ka j d K Lg M2 E4 En V2);[exact (lin3xw2_num.scale_a ka K)|exact (lin3xw2_num.scale_P ka K)]. }
 destruct (lin3xx5_lift.base_exact ka b (j+6) (S (S d)) K V2 Data left (produced ka j d) Rr (conj (lin3ya5_lift.produced_gap ka j d K M2 E4) Wu) Band)
   as (jj & J1 & v & vs & g & p & rest & Rt & Bs & Lv & Pay & Bv & Rear & HB & Gap & Path).
 assert (Lg':8<=j) by (unfold j,nextEight;clear;lia).
 assert (V1:valOKh ka (j+6) (S (S d)+1)).
 { pose proof (V0 (j+4) (S d) ltac:(clear;lia)) as V4. pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V2) as E2. replace (S (S d)+1) with (2+S d) by (clear;lia). unfold valOKh in V4|-*. clear - V4 d j ka;lia. }
 assert (Cap:(capK ka<=tokJ ka (j+6) (S (S d)+1))%Z).
 { assert (E2:(0<=lin3e134_tok.expZ (j+6) (2+S (S d)))%Z) by (rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y ka K (j+6) (2+S (S d)) ltac:(lia) E2) (proj2 En)) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (2+S d) ltac:(lia) ltac:(rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;lia)) as Y1.
   replace (S (S d)+1) with (2+S d) by (clear;lia).
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (2+S d) ltac:(clear - d;lia) ltac:(rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ex a d j;lia)))).
   replace (S (2+S d)) with (2+S (S d)) in Y1 by (clear;lia).
   pose proof (lin3e92_inv.Yq_pos ka K (j+6) (2+S (S d)) ltac:(clear - d;lia) ltac:(rewrite <-Ei;exact Ex)). lia. }
 pose proof (lin3e704_hidden.hidden_trail ka (pairBase ka o k+10) a (S (S d)) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K F ltac:(clear - A4 Ea a k ka;lia) ltac:(clear - d;lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(clear;lia) ltac:(replace (g+2-2)%N with g by (clear;lia);exact Gap)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k;lia)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z) by lia.
 assert (Fits:headFitsO o n h (S (S d))).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;lia).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u;lia)).
   pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z0 a ka m u;lia))) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D). rewrite M in D.
   destruct u as [|v0];[lia|]. replace (S v0-1) with v0 by (clear - A4 a;lia).
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S (S d)) _ _ v0 B D ltac:(clear - d;lia) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S (S d)) v _ _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|exact End].
Qed.
Theorem quad_line o n Fb b Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeFour -> quadBandO b n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c -> quadTail o n Fb b h a (S (S d)) Rr c.
Proof.
 intros ka k j d h a L Room2 F Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 pose proof Test as (One & M2 & E4 & En & NoPay). pose proof (proj1 One) as One'.
 assert (Count:2*fourMore k<=cntA (S n) o) by (unfold fourMore;lia).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One' C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One') Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst fourthArrival] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (_ & Data & ->).
 set (g0:=cycleRear ka j d w) in *.
 destruct (quad_tail o n Fb b Q (olderRuns ka g0 Rr) L Room2 F Test Band Data) as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & End).
 destruct (lin3w59_price.rear_price_base ka (indexO o Q+8) (S (S (countO o Q))) s x K A C (conj One (conj M2 E4))) as (RP & RN).
 exists v. exists vs. exists g. exists p. exists rest. exists g0. exists Rt. exists dst. split.
 { refine (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) _).
   - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
     unfold lin3w_wipe.CHr in Move.
     pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
     rewrite app_nil_r in U. rewrite U in Move.
     replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
     replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
     exact Move.
   - rewrite (lin3f01_enter.older_runs ka g0 Rr) in Path. exact Path. }
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|exact End].
Qed.
Theorem quad_pair n b q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka false h in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeFour ->
 lin3xx5_lift.exactOK ka b (lin3e701_range.deficit ka (j+6) (2+S (S d))) (produced ka j d) ->
 lin3e787_pair.pairSite n q rear MergeFour c ->
 quadTail false n (lin3e91_chain.Fb1R (S n)) b h a (S (S d)) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) c.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [afterFirst fourthArrival] in After. fold ka in After. destruct After as (_ & Data & ->).
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 destruct (lin3w59_price.rear_price_four ka q s x K A C Test) as (RP & RN). cbv zeta in RP,RN. fold k in RP,RN. fold j d in RP,RN.
 fold d in Test. rewrite Ej2 in Test.
 set (g0:=cycleRear ka j d (lowerGap ka j d (bigToken s x))) in *.
 pose proof (quad_tail false n (lin3e91_chain.Fb1R (S n)) b q (olderRuns ka g0 (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear))) as W.
 cbv zeta in W. unfold quadBandO in W. cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 destruct (W ltac:(exact L) Cnt F Test Band Data) as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & End).
 exists v. exists vs. exists g. exists p. exists rest. exists g0. exists Rt. exists dst. rewrite (lin3f01_enter.older_runs ka g0 _) in Path.
 split;[exact Path|]. split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|exact End].
Qed.
End lin3ya5_site.

Module lin3ya5_reg.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_three
 lin3xt6_reg lin3xu9_reg.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The stop of the fourth merge's shorter child on pinch and fold: one law (quad_exit) for any Route, one proof of the parts over RegRoute. The only
   premise on the stop is the band of the date (exactDrop). Exit: KV, turned by the first saved marker to the front FE. *)
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation uS := lin3w60_step.uS.
Local Notation exactDrop := lin3xx5_num.exactDrop.
Local Notation sideR := lin3ya5_route.sideR.
Definition quadQ n (RT:Route false n) := lin3ya5_route.quadW RT (uS n) (S (S (3+2*(lastTurn (level n)+2)))).
Theorem quad_exit n z (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=S (S (S (S (18+4*q)))) in let a:=lin3h94_tail.trailIndexO k false h in let t:=S (S (3+2*(q+2))) in
 k=z+7 -> exactDrop k q -> siteR n rear src ->
 exists v R mid,src -[tm]->+ mid /\ (lin3e37_lean.L6K k<=v)%N /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t v R mid /\
  rt_land RT (Fb1R m) h a t v R (lin3ya5_route.quadP RT (uS n) t) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz B (_ & Site). assert (K7:7<=k) by (clear -Kz;lia). fold k q in Site.
 rewrite (lin3xx5_num.drop_choose' k q B) in Site. cbn [lin3e787_site.selected] in Site.
 pose proof (lin3xx5_num.drop_spec' k (PeanoNat.Nat.lt_le_incl _ _ K7) B) as Test. pose proof (lin3xx5_num.drop_exact (sideR RT (uS n)) k (PeanoNat.Nat.lt_le_incl _ _ K7) B) as Band.
 destruct (lin3ya5_site.quad_pair n _ q rear src (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl Test Band Site) as (v & vs & g & p & rest & G0 & Rt & mid & Run & Pay & Bv & Rear & RP & RN & At).
 fold k in Pay,Bv,Rear,RP,RN,At.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Cnt. fold k q in Cnt.
 pose proof (proj1 (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7))) as L. fold k q in L.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (Eu:lin3h94_tail.turnsLeftO false m h=uS n).
 { unfold uS,lin3e705_gate.tailPairs. fold k q m. change (lin3h94_tail.turnsLeftO false m h) with (turnsLeft m h). f_equal. unfold h. clear. lia. }
 pose proof (lin3xx5_quad.quad_land_anym false n RT (Fb1R m) q v vs g p rest G0 Rt (lin3e20_zone.trailRuns (previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];(clear - q; lia)).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];(clear - q; lia)).
 rewrite Ej,Ed in T. change (S (S (S (S (lin3h05_origin.pairsO false q))))) with h in T. fold m in T. rewrite Eu in T.
 exists v,(lin3e20_zone.trailRuns (vs++[g]) Rt),mid. split;[exact Run|]. split;[exact Pay|]. split;[exact At|].
 exact (T L Cnt Test U4 Pay Bv Rear RP RN).
Qed.
Theorem quad_drop_reading n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> exactDrop k q ->
 quadQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1).
Proof.
 intros RG k q Kz P64 B Lim. pose proof RG as [Er Ex Ld]. assert (K7:7<=k) by (clear -Kz;lia).
 unfold lin3xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (quad_exit n z RT rear c Kz B Site) as (v0 & R & src & Run0 & Pay & At & L). fold k q in Pay,At,L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 set (m:=S n) in *. set (gs:=previousGaps k q) in *. set (w:=quadQ n RT) in *.
 destruct (lin3xu6_reg.size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as J0. fold q in J0.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (Q64:64<=w).
 { unfold w,quadQ,lin3ya5_route.quadW. rewrite Ex. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). clear -W1 Tg0. unfold PK. lia. }
 assert (Pa:lin3i03_front.passedM (M (Fb1R m)) m false w 3 (lin3e20_zone.trailRuns gs rear) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3h96_walk.deadR. change (S m+2) with k. unfold lin3ya5_route.quadP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 rewrite <-Len in Lim,J0|-*.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run) (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Section Parts.
Variables (n0 z:nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Theorem quad_drop_reg RT M : RegRoute n RT M -> exactDrop k q -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1).
Proof.
 intros RG B Sz. assert (Rm:quadQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 apply (quad_drop_reading n z RT M RG Kz P64 B). fold k q. clear -Rm. lia.
Qed.
Theorem quad_drop_pinch : k mod 4=2 -> exactDrop k q -> StopOK n z (S q).
Proof.
 intros M2 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (quadQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold quadQ,lin3ya5_route.quadW,lin3ya5_route.sideR,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q.
   assert (C:(if lin3e709_walk.lastSide true (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide true (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide true (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (quad_drop_reg _ _ (reg_pinch n Ev Two) B Sz)]|exact Sz].
Qed.
Theorem quad_drop_fold : k mod 4=3 -> exactDrop k q -> StopOK n z (S q).
Proof.
 intros M3 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (quadQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold quadQ,lin3ya5_route.quadW,lin3ya5_route.sideR,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q.
   assert (C:(if lin3e709_walk.lastSide false (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide false (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide false (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (quad_drop_reg _ _ (reg_fold n Ev One) B Sz)]|exact Sz].
Qed.
End Parts.
End lin3ya5_reg.

Module lin3xy5_num.
(* The short word of the fourth merge is decided, with the date and the measured exponent as arguments.  a = 2^pK.
   drop_at    : at any date (i, d) with the stop test MergeFour, amount m = 2^s * o, o odd, 2 pK / 5 <= s, and the band 11 a <= 75 N4 m, 5 N4 m < a:
                lin3xx5_lift.exactOK for the merge's deficit and the exact gap `produced` (lin3xx5_core.exact_core).  lin3xx5_num.drop_exact is the case of the ordinary origin.
   meas_formL : the line: measuredL k q = 1479 cqK 1021^(2q+6) 2^(78+16q).   v_bandL : its band gives pK <= 199 + 2k + 36q.
   drop_exactL: drop_at at the line's date (17+8(q+2), 2+2(q+2)), k >= 9. *)
Import lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard lin3e92_inv lin3e308_factor
 lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Local Notation measuredL := lin3h92_meter.measuredL.
Local Opaque lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn.
Definition exactBand (a Y:Z) : Prop := 11*a<=75*Y /\ 5*Y<a.
Theorem drop_at b k i d m s o : (7<=k)%nat -> (7<=i)%nat -> lin3e224_class.largeExp k i d -> lin3e787_stop.stopSpec k i d lin3e787_stop.MergeFour ->
 lin3e308_gate.amount k i d=m -> m=2^s*o -> Z.odd o=true -> 0<=s -> 2*pK k/5<=s -> exactBand (2^pK k) (N4*m) ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (i+6) (2+S (S d))) (lin3e222_pair.produced k i d).
Proof.
 intros K I7 LE Sp U Hm Od S0 Sv (Lo & Hi). pose proof Sp as (_ & M2 & E4 & En & _).
 pose proof (lin3e308_test.four_valid _ _ _ LE (i+6)%nat (S (S d)) ltac:(lia)) as V.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(clear - K;lia) LE) as (_ & _ & A6 & _). rewrite U in A6.
 assert (E:expOK (i+6) (2+S (S d))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 pose proof (lin3xx5_rest.produced_form k i d ltac:(lia) LE (proj1 M2) E4) as PF. cbv zeta in PF. rewrite U in PF.
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S d)) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & Zn & H3 & EX). cbv zeta in H3.
 change (Yq k (i+6) (2+S (S d))) with (lin3e308_gate.amount k (i+6) (S (S d))) in Z0. rewrite A6 in Z0.
 pose proof (lin3xx5_num.def_alg _ _ _ _ H3) as Hc. rewrite <-Z0 in Hc.
 pose proof (lin3xu9_site.cross_room k _ _ ltac:(lia) E En) as Top.
 set (a:=2^pK k) in *.
 pose proof (u_le k ltac:(lia)) as Hu. fold a in Hu.
 assert (Lo':11*a<75*(5*z+2)).
 { pose proof (lin3xw2_num.pow_three (pK k) ltac:(unfold pK;lia)) as M. fold a in M. rewrite <-Z0. clear - Lo M. assert (11*a<>75*(N4*m)) by (intro Q;apply M;clear - Q;lia). lia. }
 assert (Big2:1024<=a) by (pose proof (lin3xw2_num.scale_a k ltac:(clear - K;lia));(clear - H Hi Hm Lo a;lia)).
 assert (Bt:352*(16*(a*a*a*a))<15*lin3e701_range.deficit k (i+6) (2+S (S d))) by (exact (lin3ya5_num.edge_above a _ z _ Big2 Hu Zn H3 352 ltac:(lia) ltac:(clear - Lo';lia))).
 rewrite EX in Top. fold a in EX.
 pose proof (lin3ya5_lift.produced_sharp k i d ltac:(clear - K;lia) M2 E4) as Wl.
 assert (M0:0<=m) by (clear - Lo Big2;lia).
 assert (Ex:lin3e774_residue.scale (lin3e35_kap.PK k)=16*(a*a*a*a)) by exact EX.
 assert (Bd:352*lin3e774_residue.scale (lin3e35_kap.PK k)<15*lin3e701_range.deficit k (i+6) (2+S (S d))<=480*lin3e774_residue.scale (lin3e35_kap.PK k)).
 { rewrite Ex. clear -Bt Top. lia. }
 clear Top Bt Lo' Z0 H3 A6 U V LE Sp En E4 M2.
 exact (lin3xx5_core.exact_core k b _ _ m s o (PeanoNat.Nat.lt_le_incl _ _ K) PF Hc Bd Wl Hm Od S0 Sv M0 Hi).
Qed.
Lemma meas_formL k q : let x:=Z.of_nat q in measuredL k q=(1479*lin3e83_law.cqK k*1021^(2*x+6))*2^(78+16*x).
Proof.
 intro x. unfold lin3h92_meter.measuredL,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (q+2)) with (x+2) by (unfold x;lia).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+6) with (2*(x+2)+2) by ring. replace (78+16*x) with (16*(x+2)+46) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 2) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 46) by lia. ring.
Qed.
Lemma v_bandL k x : (3<=k)%nat -> 0<=x -> 2^pK k<=7*(N4*((1479*lin3e83_law.cqK k*1021^(2*x+6))*2^(78+16*x))) -> pK k<=199+2*Z.of_nat k+36*x.
Proof.
 intros K X0 M. pose proof (lin3xx5_core.v_band k x (90+16*x) K X0 eq_refl) as V.
 assert (E1:1021^(2*x+9)=1021^3*1021^(2*x+6)) by (rewrite <-Z.pow_add_r by (clear - X0;lia);f_equal;ring).
 assert (E2:2^(90+16*x)=2^12*2^(78+16*x)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 assert (C0:0<=lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(clear;lia) ltac:(clear - K;lia));(clear - X0;lia)).
 assert (P1:0<=1021^(2*x+6)) by (apply Z.pow_nonneg;lia). assert (P2:0<=2^(78+16*x)) by (apply Z.pow_nonneg;lia).
 rewrite E1,E2 in V. set (g:=lin3e83_law.cqK k*1021^(2*x+6)*2^(78+16*x)).
 assert (G0:0<=g) by (unfold g;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];assumption).
 replace (1479*lin3e83_law.cqK k*(1021^3*1021^(2*x+6))*(2^12*2^(78+16*x))) with (1479*1021^3*2^12*g) in V by (unfold g;ring).
 replace (1479*lin3e83_law.cqK k*1021^(2*x+6)*2^(78+16*x)) with (1479*g) in M by (unfold g;ring).
 clear - V M G0. change (1021^3) with 1064332261 in V. change (2^12) with 4096 in V. assert (H:2^pK k<=7*(1479*1064332261*4096*g)) by lia. specialize (V H). lia.
Qed.
Theorem drop_exactL b k q : (9<=k)%nat -> let d:=(2+2*(q+2))%nat in lin3e224_class.largeExp k (17+8*(q+2)) d ->
 lin3e787_stop.stopSpec k (17+8*(q+2)) d lin3e787_stop.MergeFour -> exactBand (2^pK k) (N4*measuredL k q) ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (17+8*(q+2)+6) (2+S (S d))) (lin3e222_pair.produced k (17+8*(q+2)) d).
Proof.
 intros K9 d LE Sp B. pose proof (meas_formL k q) as MF. cbv zeta in MF. pose proof B as (Lo & Hi).
 assert (A0:0<2^pK k) by (apply Z.pow_pos_nonneg;[reflexivity|unfold pK;clear;lia]).
 assert (VB:=v_bandL k (Z.of_nat q) ltac:(clear - K9;lia) ltac:(clear;lia) ltac:(rewrite <-MF;clear - Lo Hi A0;lia)).
 pose proof (lin3e92_crossz.pK_big k ltac:(clear - K9;lia)) as PB.
 refine (drop_at b k (17+8*(q+2))%nat d (measuredL k q) (78+16*Z.of_nat q) (1479*lin3e83_law.cqK k*1021^(2*Z.of_nat q+6)) ltac:(clear - K9;lia) ltac:(clear;lia) LE Sp (lin3h92_meter.meter_formulaL k (q+2)) _ (lin3xx5_core.odd_o k (2*Z.of_nat q+6) ltac:(clear;lia)) ltac:(clear;lia) _ B).
 - rewrite MF. ring.
 - apply Z.div_le_upper_bound;[lia|]. clear - VB PB K9. lia.
Qed.
End lin3xy5_num.
