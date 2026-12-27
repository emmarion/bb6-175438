(* 31 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e106_to_e194_cut
 e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e196_balance_to_balance e196_to_e205_collision e197_bounds_to_dash
 e197_to_e213_contact e19_to_e21_chk e213_to_e220_choice e26_to_e485_digits e30_to_e40_chk e354_to_e484_width e36_to_e78_old e48_to_e88_norm
 e51_to_e93_frz e54_to_e121_law e74_to_e196_spill e76_to_e121_irr e82_to_e90_run e83_to_e89_tokj e84_to_zq_form e89_arr_to_arr e89_to_e701_range
 e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e208_count.
Import lin3r_rules lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e196_short lin3e107_cons lin3e190_merge lin3c3_marker lin3e197_turn lin3e93_sweep lin3d0_closure lin3e197_span
 lin3e204_marker lin3e204_body lin3e38_lvk.
Local Open Scope nat_scope.
Lemma budget ka i X n h :
 3<=ka -> S i<=i0K ka ->
 stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
 (Z.of_nat n<=10*p4 (S (P0K ka)))%Z.
Proof.
 intros A B (_ & _ & _ & _ & H & _).
 unfold atB,full in H. rewrite (cl_P KE [] (fresh ka (S i))) in H by (discriminate || reflexivity).
 destruct (fresh_E ka (S i) A B) as [L E].
 pose proof (Ew_ub (fresh ka (S i))) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (lin3e35_cst.cellsW_le (fresh ka (S i))) as D. rewrite L in D,H.
 pose proof (gap_range ka i A B). pose proof (token_bound ka (S i) A B).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold PbK in *. rewrite base_scale in Q. cbn [hc kT tlen length tc] in H. lia.
Qed.
Lemma normal_bill W x U n k G :
 3<=x ->
 (forall l y r,
  resume l (lin3k_phi.stk (1::dg U)) (3+n) x y r -[tm]->*
  cfgK KE [0] W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r)) ->
 3*k+(3+n)+cl KE [0] W + N.to_nat G <= n + 9*length U + x + 20.
Proof.
 intros X R.
 assert (T:forall l r,
   cfgR l (3+n) (enc (2::dg U)) (([S0]^^(x-2) ++ mk6 ++ [S0]^^1 ++ mk6) *> r) -[tm]->*
   cfgR l (3*k+(3+n)) (regP [0] W) ((tc tE ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^1 ++ mk6) *> r)).
 { intros l r. specialize (R l 3 r). rewrite body,post_split in R by lia.
   rewrite !Str_app_assoc. exact R. }
 apply conserve_R in T. rewrite !length_app,!len_p1 in T.
 change (2::dg U) with ([2]++dg U) in T.
 rewrite enc_app,rl_app,rl_dg in T.
 change (rl (lin3k_phi.enc [2])) with 5 in T.
 pose proof (lin3e35_cst.cellsW_le U).
 change (cl KE [0] W) with (rl (regP [0] W)+length (tc tE)). change Sym with sym in *. lia.
Qed.
End lin3e208_count.

Module lin3e212_bill.
Import lin3r_rules lin3t_round lin3k_phi lin3d31_child lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump
 lin3e35_cst lin3e82_word lin3e136_gap lin3m2_ahalf lin3e196_spill lin3e196_short lin3e196_born lin3e107_cons lin3c3_marker lin3t_lang lin3e51_wake
 lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e205_turn lin3e205_collision lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival
 lin3e205_pair.
Local Open Scope nat_scope.
Lemma bill ka i u c X n :
 3<=ka -> S i<=i0K ka ->
 (Z.of_nat u<=60*lin3e93_sweep.p4 (S (P0K ka)))%Z ->
 (forall l r, facing ka i u l r -[tm]->* arrival4 ka i u c X n l r) ->
 (Z.of_nat n <= 65*lin3e93_sweep.p4 (S (P0K ka)))%Z.
Proof.
 intros H J U R.
 set (Y:=fresh ka (S i)).
 set (q:=PbK ka).
 assert (D:forall l r, cfgR l (3+token ka (S i)) (chX Y)
    (([S0]^^(Z.to_nat (bridgeGap ka i)) ++ WOv q ++
      [S0]^^(Z.to_nat (slack ka i u)) ++ mk6) *> r) -[tm]->*
    cfgR l n (regP [0] X) ((tc t1 ++ [S0]^^(gap4 ka i u c) ++ mk6) *> r)).
 { intros l r. rewrite !Str_app_assoc. exact (R l r). }
 apply conserve_R in D. rewrite !length_app,!len_p1 in D.
 unfold WOv,chX in D.
 change (2::dg Y++[0]) with ([2]++dg Y++[0]) in D.
 rewrite length_app,flat_len,!enc_app,!rl_app,!rl_dg,blk_len in D.
 change (rl (lin3k_phi.enc [2])) with 5 in D.
 change (rl (lin3k_phi.enc [0])) with 3 in D.
 change (length [S1;S1;S1;S1;S1;S1;S1]) with 7 in D.
 destruct (fresh_E ka (S i) H J) as [L E]. fold Y q in L.
 pose proof (lin3e35_cst.cellsW_le Y).
 pose proof (lin3e35_cst.cellsW_le (blk q (Lp q-1))) as B. rewrite blk_len in B.
 pose proof (token_bound ka (S i) H J).
 pose proof (first_room ka (S i) H J). pose proof (first_room ka i H ltac:(lia)).
 pose proof (gap_range ka i H J). unfold slack,costE,q,PbK in *. lia.
Qed.
Import lin3c2_coll lin3c2_phi.
Lemma collision_from ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, facing ka i u l r -[tm]->*
   launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r. apply progress_evstep.
 eapply evstep_progress_trans;[apply F|].
 assert (P:1<=P0K ka) by (unfold P0K;lia).
 unfold birth_cost in C. rewrite (Vpl_head _ P) in C.
 pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
    ([S0]^^(g3 ka i u c) *> mk6 *> r) M C) as Y.
 destruct A as (_ & _ & _ & _ & _ & Z).
 rewrite frozen_ls',keyE_T,keyE_g in Y by lia.
 unfold suffix. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
 replace (Z.to_nat (slack ka i u)) with (c+g3 ka i u c) by (unfold g3;lia).
 rewrite zeros_split. exact Y.
Qed.
Theorem metered ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J [U B].
 destruct (collision_from ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 assert (D:forall l r, facing ka i u l r -[tm]->* arrival4 ka i u c X (3*t+(3*k+(3+j))) l r).
 { intros l r. eapply evstep_trans;[apply C|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity. }
 split;[exact (bill _ _ _ _ _ _ H J B D)|].
 intros l r. eapply progress_evstep_trans;[exact (proj1 (turn ka i u l r H ltac:(lia) U))|apply D].
Qed.
End lin3e212_bill.

Module lin3e226_normal.
Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e136_gap lin3e17_val lin3e93_hd0 lin3e204_room lin3e204_body lin3e82_tok lin3e48_abse
 lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainInput q p V := (4*p4 q-4-2*V-Z.of_nat (6*Lp p))%Z.
Definition trainResult q p V :=
 (16*absI (trainInput q p V) (dtsN p)+16)%Z.
Definition spanOK q p V :=
 10<=p /\ p+4<=q<=4*p /\ (0<V /\ 2*V<3*p4 q)%Z.
Lemma room_parent q p V :
 spanOK q p V ->
 lin3e204_room.debit q<=6*Lp p /\ (p4 p<=trainInput q p V)%Z.
Proof.
 intros (P & (Q & L) & T & B).
 pose proof (lin3e214_end.scale_square _ P) as M.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A. rewrite !fourS in A.
 unfold lin3e204_room.debit,lin3e204_body.cap,trainInput.
 split;[clear - X P L M;nia|lia].
Qed.
Theorem normal_parent q p V W :
 spanOK q p V -> length W=S q -> (Ew W=4*V+4)%Z ->
 exists Z G k, length Z=q /\ (Ew Z-Z.of_N G=trainInput q p V)%Z /\
 (G mod 4<=2)%N /\
 forall l n r, cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(6*Lp p) *> r) -[tm]->*
 cfgR l (3*k+n) (regU [0] Z) ([S0]^^(N.to_nat G) *> r).
Proof.
 intros H L E. destruct (room_parent _ _ _ H) as (D & R).
 destruct H as (P & Q & T & A).
 destruct (lin3e204_body.stats _ _ _ L E T) as (I & B & M & F).
 rewrite fourS in F. unfold trainInput in R.
 pose proof (four_pos p) as Pos. unfold lin3e204_room.debit in D.
 destruct (finish2c tE _ _ _ (or_introl eq_refl) I B M ltac:(lia) ltac:(lia))
   as (a & Z & k & c & Ha & Ok & Id & Lw & E1 & C & Run).
 pose proof (Ew_ub Z) as Upper. rewrite Lw,<-p4_eq,fourS in Upper.
 rewrite <-p4_eq in E1.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in E1 by lia;lia).
 subst a. set (G:=N.of_nat (6*Lp p-c)).
 assert (Eq:(Ew Z-Z.of_N G=trainInput q p V)%Z) by (unfold trainInput,G;lia).
 exists Z,G,k. split;[exact Lw|]. split;[exact Eq|]. split.
 - unfold trainInput in Eq.
   destruct (Ew4 Z) as (b & Hb).
   pose proof (N.mod_lt G 4 ltac:(lia)) as U.
   pose proof (N.div_mod G 4 ltac:(lia)) as Y.
   apply (f_equal Z.of_N) in Y. rewrite N2Z.inj_add,N2Z.inj_mul in Y.
   change (Z.of_N 4) with 4%Z in Y. clear - Eq Hb U Y. lia.
 - intros l n r. unfold G. rewrite Nat2N.id.
   replace (6*Lp p) with (c+(6*Lp p-c)) at 1 by lia. rewrite zsplit.
   exact (Run l n ([S0]^^(6*Lp p-c) *> r)).
Qed.
End lin3e226_normal.

Module lin3e226_train.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3d31_death lin3e17_any lin3e82_word lin3e17_val lin3e98_train lin3e51_wake lin3d0_closure
 lin3e50_btrain lin3e121_law lin3e48_abse lin3e205_arrival lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainInput q p V := (4*p4 q-4-2*V-Z.of_nat (6*Lp p))%Z.
Definition trainResult q p V :=
 (16*absI (trainInput q p V) (dtsN p)+16)%Z.
Definition spanOK q p V :=
 10<=p /\ p+4<=q<=4*p /\ (0<V /\ 2*V<3*p4 q)%Z.
Import lin3e226_normal.
Definition trainExit q p := q+p+2.
Theorem parent_train q p V W :
 spanOK q p V -> length W=S q -> (Ew W=4*V+4)%Z ->
 exists X k, length X=trainExit q p /\ Ew X=trainResult q p V /\
 forall l n r,
 cfgR l n (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros H L E.
 destruct (normal_parent _ _ _ _ H L E) as (Z & G & a & Lz & Ez & M & P).
 pose proof (proj2 (room_parent _ _ _ H)) as T. rewrite p4_eq in T.
 assert (Nw:Z<>[]) by (intro U;rewrite U in Lz;cbn in Lz;destruct H as (_ & D & _);lia).
 destruct (AnyE_dts2 p (Ew Z-Z.of_N G)%Z G 0%Z M ltac:(lia) ltac:(lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN p) _ _ Nw HA)
    as (Y & j & LY & EY & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro U;rewrite U in LY;cbn in LY;destruct H;(clear - H H0 LY Lz;lia)) HC ltac:(clear - EY HB;lia))
    as (X & k & LX & EX & B).
 exists X,(k+j+a). split;[unfold trainExit;lia|]. split.
 - unfold trainResult. rewrite EX,EY,Ez. reflexivity.
 - intros l n r. eapply evstep_trans;[apply P|]. rewrite <-dts_dtsN.
   eapply evstep_trans;[exact (A l (3*a+n) (Db *> r))|].
   replace (3*(k+j+a)+n) with (3*k+(3*j+(3*a+n))) by (clear;lia). exact (B l _ r).
Qed.
End lin3e226_train.

Module lin3e356_down.
Import lin3r_rules lin3r_round lin3w_wipe lin3e17_any lin3e82_word lin3e107_cfold lin3e203_ret lin3e203_train lin3e136_dv lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Theorem down_sum q W V g n :
 2<=q -> active q W V -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W)<=p4 (S q))%Z ->
 forall l r, exists y, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 ((Z.of_nat y+Z.of_nat (remains q V g)) mod 4=(Z.of_nat (n+cl KV [0%nat] W+g)+1) mod 4)%Z /\
 cfgK KV [0] W l n ([S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q (remains q V g) r).
Proof.
 intros H A B C T l r. destruct (covers _ _ _ _ H A C) as (M & D).
 destruct A as [L E]. pose proof (Ew_ub W) as U. rewrite L,E,<-p4_eq in U.
 assert (J:Rep (KV,[0],q,(V-Z.of_nat g)%Z) W (N.of_nat g)).
 { split;[intro F;rewrite F in L;cbn in L;lia|].
   split;[exact L|]. split; [reflexivity|]. unfold Eh;cbn [hv];lia. }
 destruct (death_V 0 q _ W _ H J ltac:(lia) ltac:(lia) D l n r) as (y & R & Y).
 rewrite Nat2N.id in R. exists y. split;[lia|]. split;[|exact R].
 unfold remains. rewrite Z2Nat.id by exact D. unfold gdead. clear - Y. lia.
Qed.
End lin3e356_down.

Module lin3e356_drop.
Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e107_cfold lin3e196_short lin3e17_val
 lin3c3_marker lin3e51_wake lin3e82_tok lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret
 lin3e209_supply lin3e209_drop lin3e212_upper lin3e213_train lin3e356_down lin3e204_marker lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Lemma gap_y ka i x y : 2<=y -> 0<beyondDb ka i x y ->
 (Z.of_nat (beyondDb ka i x y) mod 4=(Z.of_nat y-2) mod 4)%Z.
Proof.
 unfold beyondDb,endI,postI,gdead. intros L B.
 rewrite fourS in B |- *. lia.
Qed.
Theorem drop_sum ka i x y u c X n :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 c<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z ->
 forall l r, exists v, (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 ((Z.of_nat v+Z.of_nat (afterV ka i x y u c)) mod 4=
   (Z.of_nat (n+cl K1 [0%nat] X+gap4 ka (S (S i)) u c)+Z.of_nat y+1) mod 4)%Z /\
 arrival4 ka (S (S i)) u c X n l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U C L E N0 l r.
 pose proof (before_train ka _ u c H J C U) as B.
 pose proof (supply ka i x y H V Y) as D.
 pose proof (high_value ka _ H J) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 set (a:=S (S i)) in *. set (p:=P0K ka) in *.
 set (g:=gap4 ka a u c) in *.
 set (I:=(arriveV ka a-Z.of_nat g)%Z).
 set (b:=payDb p) in *. set (h:=beyondDb ka i x y) in *.
 pose proof (easy_train p I (N.of_nat b) ltac:(lia)
   ltac:(unfold I;lia) ltac:(unfold I;lia) ltac:(unfold b,payDb;lia)) as T.
 assert (M: Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split; [intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat b)) _ T _ _ M l n ([S0]^^(h-b) *> mk6 *> r)) as (W & G & j & P & R & Count).
 rewrite nat_N_Z in P,R.
 change (Rep (KV,[0],tsize p,(markV p I-Z.of_nat b)%Z) W G) in P.
 destruct P as (_ & Len & _ & Val). unfold Eh in Val. cbn [hv] in Val.
 pose proof (grown p I ltac:(lia) ltac:(unfold I;lia)) as Z. fold b in Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (tsize p+3)) ltac:(lia) ltac:(lia)) as Pos. fold (power (tsize p)) in Pos.
 pose proof (train_budget p X n g ltac:(clear - H0 H1 p;lia) L N0 (proj2 B)) as Bound.
 cbn [clS olen1] in Count. rewrite !Nat2N.id in Count.
 destruct (down_sum (tsize p) W (Ew W) (N.to_nat G+(h-b)) j ltac:(unfold tsize;(clear - H0 H1 p;lia))
   (conj Len eq_refl) ltac:(clear - I Val Z b p;lia) ltac:(clear - D Pos b h p;lia) ltac:(unfold b in Count; (clear - Bound Count g p;lia)) l (mk6 *> r)) as (v & F & Sum & S1).
 exists v. split;[exact F|].
 unfold afterV. cbv zeta. fold p a g I h.
 assert (DB:(Z.of_nat h mod 4=(Z.of_nat y-2) mod 4)%Z) by
  (apply gap_y;clear - Y D Pos;lia).
 split.
 { unfold remains in Sum |- *.
   replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by (clear - D I Pos Val b h p;lia).
   pose proof (mass_formula (S (S p))) as Train. unfold trainMass in Train.
   clear - Count Sum D DB Train Pos. lia. }
 unfold remains in S1 |- *.
 replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by (clear - D I Pos Val b h p;lia).
 cbn [objsV] in R. rewrite !Nat2N.id,dts_dtsN in R.
 change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in R.
 unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by (clear - D Pos b h p;lia).
 unfold h,beyondDb in R. fold (beyondDb ka i x y) in R |- *. fold h.
 rewrite zsplit in S1.
 eapply evstep_trans;[|exact S1].
 replace h with (b+(h-b)) at 1 by (clear - D Pos b h p;lia). rewrite zsplit. exact R.
Qed.
End lin3e356_drop.

Module lin3e356_two.
Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res lin3e196_short lin3e196_born lin3c3_marker lin3e204_end lin3e203_ret lin3e209_supply
 lin3e209_drop lin3e204_marker lin3e356_width lin3e356_drop lin3e212_bill lin3e205_turn lin3e93_sweep.
Local Open Scope nat_scope.
Theorem two_sum ka i x y u :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 forall l r, exists c v, birth_cost (P0K ka) c /\ c<=4 /\
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 ((Z.of_nat v+Z.of_nat (afterV ka i x y u c)) mod 4=
   (Z.of_nat u+Z.of_nat (pair_width ka (S (S i)))+Z.of_nat y-2) mod 4)%Z /\
 input ka (S (S i)) u l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->+
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U l r.
 destruct (metered ka _ u H J U) as (c & X & n & M & F & Sx & E & N0 & P).
 destruct (drop_sum ka i x y u c X n H J V Y U F Sx E N0 l r)
    as (v & R & Cong & D).
 exists c,v. split;[exact M|]. split;[exact F|]. split;[exact R|]. split.
 - pose proof (arrival_width _ _ _ _ _ _ P) as Mass. clear - Mass Cong. lia.
 - eapply progress_evstep_trans;[apply P|exact D].
Qed.
End lin3e356_two.

Module lin3e359_end.
Import lin3e82_word lin3e197_turn lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition end_size p := (2*p+tsize p)%nat.
Definition next_size p := (2+end_size p)%nat.
Definition afterDd q T := -32*T-48+64*p4 q.
Definition finishPay p := Z.to_nat (p4 (2*p)).
Lemma end_room p : (10<=p)%nat ->
 let q:=Z.of_nat (end_size p) in
 4*(mdZ q+1)+32*q+124<=p4 (2*p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (2*p) ltac:(lia)) as T.
 unfold mdZ,q,end_size,tsize. repeat (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *; progress cbn [Nat.add] in *).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_end p T : (10<=p)%nat -> bres T=2%nat ->
 let q:=end_size p in let z:=p4 (2*p) in
 100*z<=T<=2*p4 q-100*z ->
 vend (K1,[],q,T) true (N.of_nat (finishPay p)) =
 Some (KE,[0%nat],next_size p,afterDd q T-Z.of_nat (finishPay p)) /\
 12*Z.of_nat (next_size p)<=afterDd q T-Z.of_nat (finishPay p) /\
 afterDd q T<=p4 (S (next_size p)).
Proof.
 intros H B q z A. pose proof (end_room _ H) as R. cbv zeta in R. fold q z in R.
 pose proof (four_pos (2*p)) as P. fold z in P.
 assert (L:0<=mdZ (Z.of_nat q)) by (unfold mdZ;nia).
 assert (G:Z.of_nat (finishPay p)=z) by (unfold finishPay;fold z;lia).
 unfold next_size,afterDd. fold q. change (2+q)%nat with (S (S q)).
 rewrite base_scale,base_scale,fourS.
 split;[|lia]. unfold vend,lval. rewrite B,nat_N_Z. cbn [hv Nat.even].
 change (Z.of_nat 2) with 2.
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
End lin3e359_end.

Module lin3e359_turn.
Import lin3k_phi lin3e82_word lin3e136_gap lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition tailV p J :=
 (-J+3+p4 (S (tsize p)))/2-(2*p4 (wide p)-2).
Definition windowV p J :=
 bres J=1%nat /\
 997*p4 (S (wide p))<=J<=p4 (S (tsize p))-500*p4 (S (wide p)).
Lemma square_room p : (10<=p)%nat ->
 let q:=Z.of_nat (tsize p) in
 8*(mqZ q+1)+24*q+64<=p4 (wide p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (wide p) ltac:(unfold wide;lia)) as T.
 unfold mqZ,q,tsize. unfold wide in *. repeat (progress (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *)).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_turn p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=p4 (S (wide p)) in
 vmk (KV,[0%nat],q,J) (N.of_nat (6*Lp (wide p-1)))=Some (K1,[],q,tailV p J) /\
 Nat.even (bres (tailV p J))=true /\
 248*z<=tailV p J<=2*p4 q-498*z.
Proof.
 intros H (B & L & U) q z.
 pose proof (square_room _ H) as R. cbv zeta in R. fold q in R. assert (Zeq:z=4*p4 (wide p)) by apply fourS.
 pose proof (four_pos (S (wide p))) as A. fold z in A,L,U. fold q in U.
 assert (M:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 assert (G:Z.of_N (N.of_nat (6*Lp (wide p-1)))=2*p4 (wide p)-2).
 { pose proof (p4_Lp (wide p-1)) as M1. replace (S (wide p-1)) with (wide p) in M1 by (unfold wide;lia). lia. }
 split.
 - unfold vmk,lval. rewrite B,G. cbn [hv]. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1.
   repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
   reflexivity.
 - unfold tailV. fold q z. rewrite fourS in U |- *.
   destruct (bres_spec J) as (a & D & _). rewrite B in D. change (Z.of_nat 1) with 1 in D.
   split;[|lia]. destruct (bres_spec ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as (b & E & F).
   destruct (bres ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as [|[|[|[|t]]]];try reflexivity;lia.
Qed.
End lin3e359_turn.

Module lin3e359_train.
Import lin3e82_word lin3e17_val lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e359_turn lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_margin a b I T :
 1<=a -> 248*(4*a)<=I<=2*b-498*(4*a) ->
 15*T=15*a*(I+2)-8*a*a-22 ->
 100*a<=T<=2*(a*b)-100*a.
Proof.
 intros A H E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj1 H)) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj2 H)) as U.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) A) as R. ring_simplify in E. ring_simplify in L. ring_simplify in U. ring_simplify in R. split;ring_simplify;lia.
Qed.
Lemma regular_train p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=(2*p)%nat in let V:=tailV p J in
 vtrain (K1,[],q,V) (dtsN z)=Some (K1,[],(z+q)%nat,trv z V) /\
 bres (trv z V)=2%nat /\
 100*p4 z<=trv z V<=2*p4 (z+q)-100*p4 z.
Proof.
 intros H W q z V. destruct (regular_turn _ _ H W) as (_ & B & K).
 replace (wide p) with (S z) in K by (unfold wide,z;lia). rewrite base_scale,fourS in K. fold q V in K. fold V in B.
 assert (ZP: (2<=z)%nat) by (unfold z;lia).
 pose proof (four_pos z) as Pos.
 split.
 - clearbody q z V. destruct z as [|[|t]];try lia.
   rewrite dtsN_S. cbn [vtrain].
   rewrite (vmk_first [] q V t B ltac:(unfold lval;cbn [hv];lia)).
   rewrite (vtrain_dts K1 (or_introl eq_refl) [] t (S q) (I1of V t) (bres2 _ (bres_step V (S t)))).
   assert (T:thr t (lval [] (S q) (I1of V t))=true).
   { apply thr_suff. unfold lval,I1of. cbn [hv]. rewrite <-!p4_eq.
     rewrite base_scale in K,Pos. rewrite base_scale. lia. }
   rewrite T. replace (S t+S q)%nat with (S (S t)+q)%nat by lia.
   change (trv (S (S t)) V) with (trv (S t) (4*V+6-2*4^Z.of_nat (S (S t)))).
   unfold I1of. replace (4*V+4-(2*4^Z.of_nat (S (S t))-2)) with (4*V+6-2*4^Z.of_nat (S (S t))) by ring. reflexivity.
 - split;[destruct z;[lia|apply bres_trv]|].
   rewrite p4plus. apply (train_margin _ _ V);[lia|lia|apply trv_formula].
Qed.
End lin3e359_train.

Module lin3e359_walk.
Import lin3r_rules lin3d25_train lin3d27_death lin3e107_cfold lin3e17_val lin3c3_marker lin3e51_sweepv lin3e116_abs lin3e197_dash lin3e12_place
 lin3e209_supply lin3e359_turn lin3e359_train lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition returnV p J := afterDd (end_size p) (trv (2*p) (tailV p J)).
Definition fee p := tlenN (dtsN (2*p))+15.
Theorem finish_regular p J W G : 10<=p -> windowV p J ->
 Rep (K1,[],tsize p,tailV p J) W G ->
 let q:=next_size p in let V:=returnV p J in let b:=finishPay p in
 (12*Z.of_nat q<=V-Z.of_nat b /\ V<=p4 (S q))%Z /\
 forall l j r, exists X N n, Rep (KE,[0],q,(V-Z.of_nat b)%Z) X N /\
 n+cl KE [0] X+N.to_nat N=j+cl K1 [] W+N.to_nat G+(fee p+b) /\
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> trainR (dtr (wide p-1))
   (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^b *> r)) -[tm]->*
 cfgK KE [0] X l n ([S0]^^(N.to_nat N) *> r).
Proof.
 intros H A R q V b.
 destruct (regular_train p J H A) as (T & B & F).
 destruct (regular_end _ _ H B F) as (E & L & U).
 split;[exact (conj L U)|].
 assert (C:vobj (K1,[],tsize p,tailV p J) (OA (dtsN (2*p)) (N.of_nat b)) =
   Some (KE,[0],q,(V-Z.of_nat b)%Z)).
 { cbn [vobj]. rewrite T. exact E. }
 intros l j r.
 destruct (vobjXC_ok _ (OA (dtsN (2*p)) (N.of_nat b)) _ C W G R l j r)
  as (X & N & n & M & Run & Cost).
 exists X,N,n. split;[exact M|]. split.
 - cbn [clS olen1] in Cost. rewrite Nat2N.id in Cost. unfold fee. lia.
 - cbn [objsV] in Run. rewrite Nat2N.id in Run.
   replace (wide p-1) with (2*p) by (unfold wide;lia).
   rewrite dts_train by lia. exact Run.
Qed.
End lin3e359_walk.

Module lin3e359_return.
Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3e107_cfold lin3e136_gap lin3c3_marker lin3e51_wake lin3e38_lvk
 lin3e50_btrain lin3e82_tok lin3e197_turn lin3e197_dash lin3e12_place lin3e203_ret lin3e209_supply lin3e213_train lin3e359_turn lin3e359_end
 lin3e359_walk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition debtR q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition remR q V g := Z.to_nat (Z.of_nat g-debtR q V).
Definition trainE q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Db *> [S0]^^h *> r).
Lemma pay_down q V b g :
 10<=q -> (12*Z.of_nat q<=V-Z.of_nat b /\ V<=p4 (S q))%Z ->
 (power q<=Z.of_nat g)%Z ->
 b+12*q<=g /\ (0<=debtR q V<=power q)%Z /\
 (0<=gdead q (V-Z.of_nat g))%Z.
Proof.
 intros H A G. unfold power in G |- *. rewrite <-p4_eq in G |- *.
 replace (q+3) with (S (S (S q))) in G |- * by lia.
 rewrite !base_scale in G |- *.
 pose proof (p4_Lp (q-1)) as L. replace (S (q-1)) with q in L by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as Q. rewrite <-p4_eq in Q.
 unfold gdead,debtR. rewrite fourS in A,G |- *. lia.
Qed.
Theorem regular_return p J W G g : 10<=p -> windowV p J ->
 Rep (K1,[],tsize p,tailV p J) W G ->
 let q:=next_size p in let V:=returnV p J in
 (power q<=Z.of_nat g)%Z ->
 (0<=debtR q V<=power q)%Z /\
 forall l j r, exists v,
 (Z.of_nat v=Z.of_nat (j+cl K1 [] W+N.to_nat G+fee p)+V+p4 (S q)-4*Z.of_nat q-3)%Z /\
 (p4 (S q)<=Z.of_nat v)%Z /\
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> trainR (dtr (wide p-1))
   (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp] (trainE q (remR q V g) r).
Proof.
 intros H A M q V R.
 destruct (finish_regular _ _ _ _ H A M) as (Bounds & Run).
 set (b:=finishPay p) in *. fold q V in Bounds,Run.
 assert (Q:10<=q) by (unfold q,next_size,end_size;lia).
 destruct (pay_down q V b g Q Bounds R) as (GB & D & OK).
 split;[exact D|]. intros l j r.
 destruct (Run l j ([S0]^^(g-b) *> r)) as (X & N & n & P & Cost & T).
 assert (F:Rep (KE,[0],q,(V-Z.of_nat g)%Z) X (N.of_nat (N.to_nat N+(g-b)))).
 { destruct P as (NE & L & HH & E). split;[exact NE|]. split;[exact L|]. split;[exact HH|]. lia. }
 destruct (death_E 0 q _ _ _ ltac:(lia) F ltac:(lia) ltac:(lia) OK l n r) as (v & Path & Out).
 exists v. split;[lia|]. split;[lia|].
 replace g with (b+(g-b)) at 1 by lia. rewrite zsplit.
 eapply evstep_trans;[exact T|]. rewrite Nat2N.id,zsplit in Path.
 unfold trainE,remR,debtR. unfold gdead in Path.
 replace (Z.of_nat g-(V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8))%Z with
   (-(V-Z.of_nat g)-p4 (S q)-8*Z.of_nat (Lp (q-1))-8)%Z by ring. exact Path.
Qed.
End lin3e359_return.

Module lin3e357_m2.
Import List String lin3e35_kap.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Lemma six_size : 2*P0K 6+3=62801.
Proof. vm_compute. reflexivity. Qed.
End lin3e357_m2.

Module lin3e359_scale.
Import lin3e35_kap lin3e209_supply lin3e203_ret lin3e213_train lin3e216_room lin3e357_m2 lin3e359_end lin3e93_sweep.
Local Open Scope nat_scope.
Lemma regular_size ka n : 2*P0K ka+3=n ->
 2*next_size (P0K ka)=5*n+5.
Proof. unfold next_size,end_size,tsize. lia. Qed.
Lemma scale_six : Z.of_nat (next_size (P0K 6))=157005%Z.
Proof.
 pose proof (f_equal Z.of_nat (regular_size _ _ six_size)) as E.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in E.
 assert (V:Z.of_nat 62801=62801%Z) by (vm_compute;reflexivity).
 rewrite V in E. lia.
Qed.
End lin3e359_scale.

Module lin3e360_gap.
Import lin3e35_kap lin3e36_res lin3e136_gap lin3e205_turn lin3e205_collision lin3e205_fall lin3e205_pair lin3e208_gaps lin3e197_turn lin3e216_room
 lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseE ka := 2*P0K ka+3.
Definition startCost ka := p4 (S (S (PbK ka))).
Lemma shift_gap ka i c v :
 3<=ka -> S i<=i0K ka -> c<=4 -> (startCost ka<=Z.of_nat v)%Z ->
 let u:=Z.to_nat (startCost ka) in
 (Z.of_nat (gap4 ka i v c)=Z.of_nat (gap4 ka i u c)+Z.of_nat v-startCost ka)%Z.
Proof.
 intros H J C V u.
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (B:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train _ _ _ _ H J C B) as G.
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) (proj1 B))) as L.
 pose proof (four_pos (S (P0K ka))).
 unfold gap4,lin3e205_fall.spent,gdead,g3,lin3e205_turn.slack in G,L |- *. lia.
Qed.
Lemma deep_gap ka i c v :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 (startCost ka<=Z.of_nat v /\ 32*p4 (baseE ka)<=Z.of_nat (gap4 ka i v c))%Z.
Proof.
 intros H J C V.
 pose proof (compare_p4 (S (S (PbK ka))) (baseE ka) ltac:(unfold baseE,PbK;lia)).
 fold (startCost ka) in H0. pose proof (four_pos (baseE ka)).
 assert (D:(startCost ka<=Z.of_nat v)%Z) by lia.
 pose proof (shift_gap ka i c v H J C D). split;lia.
Qed.
End lin3e360_gap.

Module lin3e360_open.
Import lin3r_round lin3w_wipe lin3e16_res lin3e35_kap lin3e78_old lin3e96_ind lin3e137_cnt lin3e205_turn lin3e197_turn lin3e209_supply lin3e216_room
 lin3e213_train lin3e360_gap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition from_index m Fb i :=
 resN (Lres m Fb) (List.map (lin3e78_old.chk (S m+2)) (seq i (cntA m false-i))).
Lemma take_pair m Fb i v r : i+2<=cntA m false ->
 lin3w_wipe.CHr (from_index m Fb i) [2;v] [Tp] r =
 input (S m+2) i v (from_index m Fb (i+2)) r.
Proof.
 intro H. unfold from_index,input.
 replace (cntA m false-i) with (S (S (cntA m false-(i+2)))) by lia.
 replace (i+2) with (S (S i)) by lia. reflexivity.
Qed.
Lemma funds_next ka : 3<=ka ->
 (64*p4 (baseE ka)<=p4 (S (next_size (P0K ka))))%Z.
Proof.
 intro H.
 pose proof (compare_p4 (S (S (S (baseE ka)))) (S (next_size (P0K ka)))
   ltac:(unfold baseE,next_size,end_size,tsize;lia)) as T.
 rewrite base_scale,base_scale,fourS in T. lia.
Qed.
End lin3e360_open.

Module lin3e361_train.
Import lin3e17_any lin3e82_word lin3e136_gap lin3e17_val lin3e38_lvk lin3e208_marker lin3e116_abs lin3e197_turn lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition headI q g := Ew (W0 q)-Z.of_nat g.
Definition short_space q g :=
 (10<=q)%nat /\ 11<=Z.of_nat g /\ 4*Z.of_nat g<=p4 (S q).
Lemma short_value q g : short_space q g ->
 let I:=headI q g in
 12*Z.of_nat q+6<=I /\ I+11<=p4 (S q) /\
 7*p4 (S q)<=10*shift0 I /\ shift0 I<=p4 (S q).
Proof.
 intros (H & G & U) I. destruct (W0_facts q ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T. rewrite fourS in U,E |- *.
 unfold shift0,I,headI. destruct (Nat.even (bres (Ew (W0 q)-Z.of_nat g)));lia.
Qed.
Definition tailSize q := (S q+q)%nat.
Definition tailI q g := trv (S q) (shift0 (headI q g)).
Theorem short_train q g : short_space q g ->
 vtrain (K1,[0%nat],q,headI q g) (dtsN (S q)) =
 Some (K1,[0%nat],tailSize q,tailI q g).
Proof.
 intro F. destruct (short_value _ _ F) as (L & U & A & B).
 destruct F as (H & G & T).
 destruct q as [|p];[lia|].
 set (I:=headI (S p) g) in *.
 pose proof (lin3e38_lvk.p4_lin (S (S p)) ltac:(lia)) as K. rewrite <-p4_eq in K.
 rewrite dtsN_S. cbn [vtrain].
 rewrite (all_first _ _ p L U ltac:(rewrite <-p4_eq;lia)).
 assert (Hb:bres (I1of (shift0 I) p)=2%nat) by (apply bres2,bres_step).
 rewrite (vtrain_dts K1 (or_introl eq_refl) [0%nat] p (S (S p)) _ Hb).
 assert (R:thr p (lval [0%nat] (S (S p)) (I1of (shift0 I) p))=true).
 { apply thr_suff. unfold lval,I1of. cbn [hv]. rewrite <-!p4_eq.
   pose proof (base_scale p). lia. }
 rewrite R. unfold tailSize,tailI. fold I.
 replace (S p+S (S p))%nat with (S (S p)+S p)%nat by lia.
 change (trv (S (S p)) (shift0 I)) with
  (trv (S p) (4*shift0 I+6-2*4^Z.of_nat (S (S p)))).
 unfold I1of. replace (4*shift0 I+4-(2*4^Z.of_nat (S (S p))-2))
  with (4*shift0 I+6-2*4^Z.of_nat (S (S p))) by ring. reflexivity.
Qed.
End lin3e361_train.

Module lin3e361_end.
Import lin3e82_word lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e216_room lin3e213_train lin3e214_end lin3e361_train
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_arith I T z :
 1000<=z -> 7*z<=10*I -> I<=z ->
 15*T=15*z*(I+2)-8*z*z-22 ->
 100*z<=T /\ 4*T<=3*(z*z).
Proof.
 intros A L U E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) L) as L1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) U) as U1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) A) as A1.
 ring_simplify in A1. ring_simplify in L1. ring_simplify in U1.
 ring_simplify in E. split;ring_simplify;lia.
Qed.
Lemma exit_room q : (10<=q)%nat ->
 let k:=Z.of_nat (tailSize q) in
 4*(mdZ k+1)+12*k+100<=p4 (S q).
Proof.
 intros H k. pose proof (lin3e214_end.scale_square (S q) ltac:(lia)).
 unfold k,tailSize,mdZ. rewrite Nat2Z.inj_add. rewrite !Nat2Z.inj_succ in *. nia.
Qed.
Definition sizeE q := (3+tailSize q)%nat.
Definition valueE q g := -32*tailI q g-48+128*p4 (tailSize q).
Theorem train_end q g b : short_space q g -> p4 (S q)<=Z.of_N b ->
 vobj (K1,[0%nat],q,headI q g) (OA (dtsN (S q)) b) =
 Some (KE,[],sizeE q,valueE q g-Z.of_N b) /\
 30*p4 (tailSize q)<=valueE q g<=2*p4 (sizeE q).
Proof.
 intros A D. cbn [vobj]. rewrite (short_train _ _ A).
 destruct (short_value _ _ A) as (_ & _ & L & U).
 pose proof (exit_room _ (proj1 A)) as R. cbv zeta in R.
 assert (Q:4*p4 (tailSize q)=p4 (S q)*p4 (S q)).
 { rewrite <-fourS,<-p4plus. f_equal. unfold tailSize. lia. }
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct A;lia)) as H. rewrite <-p4_eq in H.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 assert (P:1000<=p4 (S q)) by (destruct A;lia).
 pose proof (short_arith _ _ _ P L U (trv_formula (S q) (shift0 (headI q g)))) as M.
 fold (tailI q g) in M.
 assert (B:bres (tailI q g)=2%nat) by apply bres_trv.
 unfold valueE,sizeE. split.
 - unfold vend,lval. rewrite B. cbn [hv Nat.even]. change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0.
   repeat match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   reflexivity.
 - rewrite p4plus. change (p4 3) with 64. lia.
Qed.
End lin3e361_end.

Module lin3e361_merge.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3b1_jump lin3e82_word lin3e107_cfold lin3e136_gap lin3e17_val lin3e190_merge lin3c3_marker
 lin3e38_lvk lin3e82_tok lin3e51_sweepv lin3e116_abs lin3e197_span lin3e216_room lin3e213_train lin3e361_train lin3e361_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition trainBill q g := 2+cl K1 [0] (W0 q)+g+(tlenN (dtsN (S q))+15).
Definition near q g l b r :=
 cfgR l 2 (lin3k_phi.enc (phiO q (2*Lp q-2)))
 (tc t1 *> [S0]^^g *> mk6 *> lin3e197_span.behind (S q) b r).
Definition long_space q b := (16*p4 (sizeE q)<=Z.of_nat b)%Z.
Lemma exit_scale q g : short_space q g ->
 let s:=sizeE q in let z:=p4 (S q) in
 (z+12*Z.of_nat s<=valueE q g<=2*p4 s /\ z<=p4 s)%Z.
Proof.
 intro F. intros s z.
 pose proof (four_pos (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as V.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 pose proof (compare_p4 (tailSize q) s ltac:(unfold s,sizeE;lia)).
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct F;lia)) as M. rewrite <-p4_eq in M.
 unfold z,s,sizeE,tailSize in *. lia.
Qed.
Theorem merge_paid q g b l r : short_space q g -> long_space q b ->
 exists X n h, data KE [] (sizeE q) (valueE q g-Z.of_nat b)%Z (trainBill q g+b) X n h /\
 near q g l b r -[tm]->* packet KE [] X l n h r.
Proof.
 intros F D. pose proof (exit_scale q g F) as ((L & U) & A).
 pose proof (four_pos (S q)). set (z:=Z.to_nat (p4 (S q))).
 assert (Zb:Z.of_nat z=p4 (S q)) by (unfold z;lia).
 assert (G:z+12*sizeE q<=b) by (unfold long_space in D;lia).
 pose proof (proj1 (train_end _ _ (N.of_nat z) F ltac:(lia))) as T.
 destruct (W0_facts q ltac:(destruct F;lia)) as (_ & L0 & NE & Eq & _).
 assert (P:Rep (K1,[0],q,headI q g) (W0 q) (N.of_nat g)).
 { split;[exact NE|]. split;[exact L0|]. split;[reflexivity|]. unfold Eh,headI. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OA (dtsN (S q)) (N.of_nat z)) _ T _ _ P l 2 ([S0]^^(b-z) *> r))
  as (X & N & n & (NX & LX & HX & V) & Run & Cost).
 cbn [clS olen1] in Cost. rewrite !Nat2N.id in Cost.
 exists X,n,(N.to_nat N+(b-z)). split.
 - unfold Eh in V. change (hv []) with 0%Z in V.
   split;[exact NX|]. split;[exact HX|]. split;[exact LX|].
   split;[split;rewrite LX;lia|]. split;[lia|unfold full,trainBill;lia].
 - unfold near,lin3e197_span.behind. rewrite Eq. replace (S q-1) with q by lia.
   rewrite dts_train by (destruct F;lia).
   cbn [objsV] in Run. rewrite !Nat2N.id,dtsN_S in Run.
   cbn [List.map trainR] in Run. rewrite lin3e0_fastphi.LpF_eq,LpN_eq in Run.
   replace (N.to_nat (6*N.of_nat (Lp q))) with (6*Lp q) in Run by lia.
   replace b with (z+(b-z)) at 1 by lia. unfold packet. rewrite !zsplit. exact Run.
Qed.
End lin3e361_merge.

Module lin3e361_zero.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3b1_jump lin3m2_ahalf lin3e190_merge lin3e38_lvk lin3e361_train lin3e361_end
 lin3e213_contact lin3e191_boundary lin3e361_merge lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition zerosE q g b :=
 Z.to_nat (Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g).
Definition countE q g b :=
 trainBill q g+b-(cellsFN (evenF (sizeE q)) 0 + zerosE q g b).
Definition remainE q g b := zerosE q g b-cOv (sizeE q).
Definition stackE q g b l K r :=
 lin3w_wipe.CHr l K (repeat Tp (S (3+countE q g b)))
  (WOv (sizeE q) *> [S0]^^(remainE q g b) *> r).
Theorem short_zero q g b : short_space q g -> long_space q b ->
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z /\
 forall l K r, near q g (ls l K) b r -[tm]->+ stackE q g b l K r.
Proof.
 intros F D. pose proof (exit_scale _ _ F) as ((_ & U) & _).
 pose proof (base_range (sizeE q)) as A.
 pose proof (lin3e38_lvk.p4_lin (sizeE q) ltac:(unfold sizeE,tailSize;destruct F;lia)) as L.
 rewrite <-p4_eq in L. pose proof (proj1 (cOv_spec (sizeE q))) as C.
 assert (S1:10<=sizeE q) by (unfold sizeE,tailSize;destruct F;lia).
 assert (Z:(Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z)
   by (unfold zerosE;unfold long_space in D;lia).
 assert (M:cOv (sizeE q)<=zerosE q g b) by (unfold long_space in D;lia).
 split;[split;[exact Z|unfold remainE;unfold long_space in D;lia]|].
 intros l K r. destruct (merge_paid q g b (ls l K) r F D) as (X & n & h & W & Run).
 assert (Cut:cutoff (evenF (sizeE q)) 0 (zerosE q g b)
   (valueE q g-Z.of_nat b+bias [] (sizeE q) tE)%Z).
 { split;[apply N.le_0_l|]. split;[unfold offset;unfold lin3e213_contact.base in Z;lia|left;reflexivity]. }
 pose proof (converge KE _ _ _ _ _ _ _ (ls l K) r 0 (zerosE q g b) ltac:(discriminate) W Cut) as T.
 eapply evstep_progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact T|].
 pose proof (bc_ovf_x (sizeE q) 0 l K (countE q g b) (remainE q g b) r (Lp_pos _)) as B.
 replace (usedF (FE (sizeE q) tE) 0 0+cOv (sizeE q)+remainE q g b)
  with (zerosE q g b) in B by (unfold usedF,remainE;rewrite Nat.sub_diag;cbn [Nat.add Nat.mul];lia).
 unfold scene. change 0%N with (N.of_nat 0). rewrite phiFN_eq. exact B.
Qed.
End lin3e361_zero.

Module lin3e361_join.
Import lin3e35_kap lin3e36_res lin3c3_marker lin3e360_open lin3e83_law lin3e361_zero lin3e359_end lin3e359_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stack8 m Fb R a g b h :=
 let ka:=S m+2 in let p:=P0K ka in
 stackE (PK ka) g b (from_index m Fb 8) [2;Z.to_nat (tok1 ka (i0K ka+a))]
    (mk6 *> trainE (next_size p) h R).
Local Opaque lin3e203_ret.power lin3e93_sweep.p4.
End lin3e361_join.

Module lin3e360_lower.
Import lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e36_ar lin3e196_short lin3e17_val lin3e205_arrival lin3e89_arr lin3e91_irr
 lin3e213_train lin3e360_gap lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cost_lead ka i a : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 (i+2=i0K ka+a)%nat -> atV ka i+1000<=KzK ka a.
Proof.
 intros H J I.
 assert (T:strength ka (S i)=2*Z.of_N (GK ka (S i))+138*Z.of_N (lK ka)+38).
 { unfold strength. rewrite (o_sZ ka (S i) H),(GKZ ka H). unfold Gz. ring. }
 pose proof (gk_GK ka H (S i) 1) as A. cbn [gk] in A.
 replace (S i+1)%nat with (i0K ka+a)%nat in A by lia.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A.
 pose proof (dZ ka H) as D. unfold dz in D.
 pose proof (PZ ka H). pose proof (lZ ka H). pose proof (gap_range _ _ H J).
 unfold atV,KzK,pZ,dZK,gZ. lia.
Qed.
Lemma value_identity ka i :
 let z:=p4 (P0K ka) in
 15*(arriveV ka i+p4 (S (baseE ka)))=
   22*(16*z*(16*z))-480*z*atV ka i-112.
Proof.
 intro z. set (p:=P0K ka) in *.
 assert (A:p4 (baseE ka)=64*z*z).
 { replace (baseE ka) with (3+(p+p))%nat by (unfold baseE,p;lia).
   rewrite !p4plus. change (p4 3) with 64. unfold z. ring. }
 unfold arriveV,delta. fold p. rewrite absI_aff,dtsN_length.
 pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-!p4_eq in D |- *. rewrite (fourS p),fourS,A. fold z in D |- *.
 ring_simplify in D. ring_simplify. lia.
Qed.
End lin3e360_lower.

Module lin3e360_next.
Import lin3r_rules lin3r_round lin3e35_kap lin3e36_res lin3c3_marker lin3e205_turn lin3e36_resK lin3e89_pop lin3e210_pair lin3e197_turn lin3e216_room
 lin3e213_train lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem next_base ka nn a y :
 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 (Z.of_nat (gapNext ka a y)=Z.of_nat y-2-roomK ka a /\
   3*p4 (baseE ka)<=Z.of_nat (gapNext ka a y))%Z /\
 forall l r, input ka (i0K ka+a) y l r -[tm]->+ atNext ka a y l r.
Proof.
 intros H F A Y.
 pose proof (low_room ka nn a H F A) as T.
 pose proof (compare_p4 (S (S (S (P0K ka)))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K. rewrite fourS in Y.
 pose proof (four_pos (S (P0K ka))).
 split;[unfold gapNext;lia|].
 intros l r. unfold input,atNext.
 apply (pop_arr ka nn a l [2;y] [Tp] r (y-2) (gapNext ka a y) (mk6 *> r) H F A).
 - repeat constructor;lia.
 - reflexivity.
 - apply peel. lia.
 - unfold gapNext; lia.
Qed.
End lin3e360_next.

Module lin3e359_size.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e204_marker lin3e204_room lin3e38_lvk lin3e208_gaps lin3e197_turn lin3e197_bounds
 lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stretch a b : S (S a)<=b -> (16*p4 (S a)<=p4 (S b))%Z.
Proof.
 intro H. pose proof (compare_p4 (S (S (S a))) (S b) ltac:(lia)) as E.
 rewrite (base_scale (S a)), (base_scale a) in E. lia.
Qed.
Lemma regular_exit p G : 10<=p -> permit p G ->
 (p4 (S (wide p))<=top_exit p G<=3*p4 (S (wide p)))%Z.
Proof.
 intros H M. destruct (child_path _ _ M) as (W & n & (L & V & _) & _).
 pose proof (Ew_ub W) as B. rewrite L,V,<-p4_eq in B.
 pose proof (span_limit _ _ ltac:(exact (Nat.le_trans 5 10 p ltac:(lia) H)) M).
 pose proof (wide_floor _ _ M).
 pose proof (stretch p (wide p) ltac:(unfold wide;lia)).
 unfold top_exit,wide in *. lia.
Qed.
Lemma regular_supply ka i c x y :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 let p:=P0K ka in
 (Z.of_nat (payDb p)<=Z.of_nat (beyondDb ka i x y)<=3*p4 (S (wide p)))%Z.
Proof.
 intros H J C D Y p.
 destruct (lin3e204_room.room _ _ _ _ H J C D) as (_ & _ & A & B).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 pose proof (regular_exit _ _ P (enabled ka i c H ltac:(lia) C)).
 pose proof (stretch (PbK ka) (wide (P0K ka)) ltac:(unfold wide,PbK;lia)).
 pose proof (p4_Lp (PbK ka)).
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as L. rewrite <-p4_eq in L.
 pose proof (four_pos (P0K ka)).
 unfold beyondDb,gdead,endI,postI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 unfold p,payDb. unfold backI,PbK in *. lia.
Qed.
End lin3e359_size.

Module lin3e358_parent.
Import lin3r_rules lin3e16_res lin3e35_kap lin3e78_old lin3e96_ind lin3e137_cnt lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash
 lin3e197_span lin3e204_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition regular_window m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 (d<=Z.of_nat g)%Z /\
 src -[tm]->+ dead ka 0 x y
 (resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2))))
 u (lin3e197_span.behind (wide p) g R).
End lin3e358_parent.

Module lin3e358_four.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e96_ind lin3e17_any lin3e107_cfold lin3e196_short lin3e196_born lin3e204_marker lin3e205_arrival
 lin3e205_pair lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e356_width lin3e212_bill lin3e358_parent lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition regular_four_at m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 (d<=Z.of_nat g)%Z /\
 exists b W n, birth_cost p b /\ b<=4 /\ length W=2*p+3 /\ Ew W=arriveV ka 2 /\
 (Z.of_nat n<=65*p4 (S p))%Z /\
 n+cl K1 [0] W+gap4 ka 2 u b+3=u+pair_width ka 2 /\
 src -[tm]->+ arrival4 ka 2 u b W n (residual m false (Lres m Fb))
 (restE (S (PbK ka)) (endI ka 0 x y) (lin3e197_span.behind (wide p) g R)).
Theorem regular_four_more m Fb R d src : 1<=m -> regular_window m Fb R d src -> regular_four_at m Fb R d src.
Proof.
 intros M (c & x & y & u & g & B & C & D & Y & U & T & G & Run).
 set (ka:=S m+2) in *. assert (I:S 2<=i0K ka) by (clear - M ka;unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));unfold ka in *;lia).
 destruct (lin3e212_bill.metered ka 2 u ltac:(unfold ka;clear - M;lia) I U) as (b & W & n & A & F & L & V & N & P).
 exists c,x,y,u,g. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact Y|]. split;[exact U|]. split;[exact T|]. split;[exact G|].
 exists b,W,n. split;[exact A|]. split;[exact F|]. split;[exact L|]. split;[exact V|].
 split;[exact N|]. split;[exact (arrival_width _ _ _ _ _ _ P)|].
 eapply progress_trans;[exact Run|]. unfold dead. unfold ka. rewrite (lin3e205_pair.next m false). apply P.
Qed.
End lin3e358_four.

Module lin3e359_low.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e107_cfold lin3e136_gap lin3e204_marker lin3e208_gaps lin3e197_turn
 lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e213_train lin3e359_size lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma low_exit p G : 10<=p -> permit p G ->
 (top_exit p G mod 4=3)%Z.
Proof.
 intros H M.
 destruct (W0_facts p ltac:(lia)) as (_ & L & _ & _ & _ & E).
 destruct (Ew4 (W0 p)) as (a & A).
 destruct (shrink_info _ _ M) as (B & _).
 apply (f_equal Z.of_N) in B. rewrite N2Z.inj_mod in B.
 change (Z.of_N 4) with 4%Z in B. change (Z.of_N 2) with 2%Z in B.
 pose proof (mass_formula (p-1)) as T. unfold trainMass in T.
 unfold top_exit,span.
 rewrite <- (lin3e93_sweep.dts_dtsN (p-1)),trainL_len,cl_P,L by (discriminate || reflexivity).
 cbn [hc kT tlen tc length].
 rewrite fourS in E. rewrite fourS. unfold afterE. lia.
Qed.
Lemma gap_residue ka i c x y :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 (Z.of_nat (beyondDb ka i x y) mod 4=1)%Z.
Proof.
 intros H J C D Y.
 pose proof (regular_supply _ _ _ _ _ H J C D Y) as F. cbv zeta in F.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 pose proof (enabled ka i c H ltac:(lia) C) as M.
 pose proof (low_exit _ _ P M) as B.
 unfold beyondDb,gdead,endI,postI,payDb in F |- *.
 rewrite fourS in F |- *. lia.
Qed.
End lin3e359_low.

Module lin3e359_mark.
Import lin3e208_marker lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma mark_arith z i t b :
 0<z -> 1000*z<=i -> i+5<=b ->
 15*t=15*z*(4*i+4-(2*(4*z)-2)+2)-8*z*z-22 ->
 1000*(z*z)<=64*t+152<=256*z*b-500*(z*z).
Proof. intros. nia. Qed.
Lemma mark_interval p I : (10<=p)%nat ->
 1000*p4 (S p)<=I -> I+11<=p4 (S (2*p+3)) ->
 1000*p4 (S (wide p))<=markV p I<=p4 (S (tsize p))-500*p4 (S (wide p)).
Proof.
 intros H A B.
 pose proof (trv_formula (S p) (I1of (shift0 I) p)) as T.
 assert (W:p4 (S (wide p))=p4 (S p)*p4 (S p)).
 { rewrite <-p4plus. f_equal. unfold wide. lia. }
 assert (Q:p4 (S (tsize p))=256*p4 (S p)*p4 (S (2*p+3))).
 { rewrite fourS. unfold tsize. rewrite p4plus,p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (S p)) as P.
 unfold markV. rewrite W,Q. unfold I1of in T |- *. rewrite <-p4_eq,base_scale in T |- *.
 assert (C:I<=shift0 I<=I+6) by (unfold shift0;destruct (Nat.even (bres I));lia).
 exact (mark_arith (p4 (S p)) (shift0 I) _ (p4 (S (2*p+3))) P ltac:(lia) ltac:(lia) T).
Qed.
End lin3e359_mark.

Module lin3e359_cross.
Import lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e107_cfold lin3e17_val lin3c3_marker lin3e51_wake lin3e204_marker
 lin3e205_arrival lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply
 lin3e359_size lin3e359_low lin3e359_mark lin3e359_turn lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition inputV ka i x y u b :=
 (markV (P0K ka) (arriveV ka (S (S i))-Z.of_nat (gap4 ka (S (S i)) u b))
   - Z.of_nat (beyondDb ka i x y))%Z.
Definition first_cost p h :=
 tlenN (dtsN (S (S p)))+(14+h)+(6+6*Lp (wide p-1)).
Theorem regular_marker ka i c x y u b X n :
 3<=ka -> S (S (S i))<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 b<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 let p:=P0K ka in let J:=inputV ka i x y u b in
 windowV p J /\
 forall l r, exists W G j, Rep (K1,[],tsize p,tailV p J) W G /\
 j+cl K1 [] W+N.to_nat G=n+cl K1 [0] X+gap4 ka (S (S i)) u b+first_cost p (beyondDb ka i x y) /\
 arrival4 ka (S (S i)) u b X n l
 (restE (S (PbK ka)) (endI ka i x y) ([S0]^^(6*Lp (wide p-1)) *> r)) -[tm]->*
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> r).
Proof.
 intros H K C D Y U B L E p J.
 pose proof (regular_supply ka i c x y H ltac:(lia) C D Y) as S1. cbv zeta in S1.
 pose proof (gap_residue ka i c x y H ltac:(lia) C D Y) as M1.
 pose proof (before_train ka _ u b H K B U) as F.
 pose proof (high_value ka _ H K) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=p) by (unfold p;lia).
 unfold inputV in J. fold p in J,L,S1,A,F,Q.
 set (g:=gap4 ka (S (S i)) u b) in *.
 set (I:=(arriveV ka (S (S i))-Z.of_nat g)%Z) in *.
 set (h:=beyondDb ka i x y) in *.
 assert (Lo:(1000*p4 (S p)<=I)%Z) by (unfold I;lia).
 assert (Hi:(I+11<=p4 (S (2*p+3)))%Z) by (unfold I;lia).
 assert (Win:windowV p J).
 { pose proof (mark_interval _ _ P Lo Hi).
   split;[unfold bres,J,markV;lia|unfold J;lia]. }
 split;[exact Win|]. intros l r.
 pose proof (easy_train p I (N.of_nat h) P Lo Hi ltac:(unfold payDb in S1;lia)) as T.
 assert (M:Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split;[intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat h)) _ T _ _ M l n
   (mk6 *> [S0]^^(6*Lp (wide p-1)) *> r)) as (W & G & j & R & Path & Cost).
 rewrite nat_N_Z in R,Path.
 change (Rep (KV,[0],tsize p,J) W G) in R.
 destruct (vmkC_ok _ _ _ _ _ (proj1 (regular_turn p J P Win)) R l j r)
  as (Z & a & k & O & Path2 & Cost2).
 exists Z,a,k. split;[exact O|]. split.
 - cbn [clS olen1] in Cost,Cost2. rewrite !Nat2N.id in Cost,Cost2. unfold first_cost. lia.
 - rewrite Nat2N.id in Path2. eapply evstep_trans;[|exact Path2].
   cbn [objsV] in Path. rewrite !Nat2N.id,dts_dtsN in Path.
   change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in Path.
   unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by (clear;lia). exact Path.
Qed.
End lin3e359_cross.

Module lin3e359_stack.
Import lin3r_rules lin3r_round lin3d25_train lin3w_wipe lin3d27_death lin3e35_kap lin3e36_res lin3e96_ind lin3e196_short lin3c3_marker lin3e205_pair
 lin3e208_gaps lin3e197_bounds lin3e197_dash lin3e197_span lin3e12_place lin3e203_ret lin3e359_turn lin3e359_cross lin3e359_end lin3e359_walk
 lin3e359_return lin3e358_four lin3e356_width lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition regular_stack m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists c x y u b v h, c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\ b<=4 /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 let J:=inputV ka 0 x y u b in
 windowV p J /\
 (Z.of_nat v=Z.of_nat (u+pair_width ka 2+first_cost p (beyondDb ka 0 x y)+fee p)
    +returnV p J+p4 (S q)-4*Z.of_nat q-6)%Z /\
 (p4 (S q)<=Z.of_nat v /\ d-power q<=Z.of_nat h)%Z /\
 src -[tm]->+ lin3w_wipe.CHr (residual m false (Lres m Fb)) [2;v] [Tp] (trainE q h R).
Theorem regular_stack_law m Fb R d src : 1<=m ->
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_four_at m Fb R d src -> regular_stack m Fb R d src.
Proof.
 intros M Pow (c & x & y & u & g & _ & C & D & Y & U & Mod & Far &
   b & X & n & _ & B & L & E & _ & Width & Path).
 set (ka:=S m+2) in *. set (p:=P0K ka) in *.
 assert (H:3<=ka) by (unfold ka;lia).
 assert (K:S (S (S 0))<=i0K ka).
 { unfold i0K. pose proof (Nat.div_le_mono 3 ka 2 ltac:(lia) H) as T.
   change (3/2) with 1 in T. lia. }
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 destruct (regular_marker ka 0 c x y u b X n H K C D Y U B L E) as (A & Run).
 set (J:=inputV ka 0 x y u b) in *.
 set (l:=residual m false (Lres m Fb)) in *.
 destruct (Run l (trainR (dtr (wide p-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> R)))
  as (W & G & j & RepW & Cost & Turn).
 destruct (regular_return p J W G g P A RepW (Z.le_trans _ _ _ Pow Far)) as (Paid & Next).
 destruct (Next l j R) as (v & Price & Lo & Back).
 exists c,x,y,u,b. exists v,(remR (next_size p) (returnV p J) g).
 split;[exact C|]. split;[exact D|]. split;[exact Y|]. split;[exact B|].
 split;[exact U|]. split;[exact Mod|]. split;[exact A|].
 split.
 - fold ka p J. fold p in Cost. clear - Width Price Cost. lia.
 - split;[split;[exact Lo|unfold remR;fold ka p J;clear - Far Paid;lia]|].
   eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Turn|exact Back].
Qed.
End lin3e359_stack.

Module lin3e371_end.
Import List lin3e51_wake lin3r_rules lin3r_round lin3d25_train lin3c3_marker lin3e38_lvk lin3e82_tok lin3e216_room lin3e214_end lin3e213_train
 lin3e213_contact lin3e203_ret lin3e213_pair lin3e136_gap lin3e359_return lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endHeight q p := S (p+q).
Definition endValue q p d := dvValue (p+q) (trainOut q p d).
Definition endToken q p d B :=
 let e:=endHeight q p in
 (Z.of_nat (B+trainMass p+10)+endValue q p d+p4 (S e)-4*Z.of_nat e-3)%Z.
Theorem train_stop q p d B l f r :
 10<=p -> p+3<=q<=3*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z ->
 ready q d B ->
 let e:=endHeight q p in let V:=endValue q p d in
 (power e<=Z.of_nat f)%Z ->
 exists y b, (p4 (S e)<=Z.of_nat y /\ Z.of_nat y=endToken q p d B /\
 Z.of_nat f-power e<=Z.of_nat b /\ Z.of_nat b=Z.of_nat f-debtR e V)%Z /\
 point q d B l (mk6 *> end_train p f r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (trainE e b r).
Proof.
 intros P Q (L & U) Ready e V G.
 assert (A:10<=p /\ p<=q<=3*p) by lia.
 pose proof (base_range q).
 assert (D:(2*value q d<3*p4 q)%Z) by (unfold value;lia).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Scale. rewrite !fourS in Scale.
 assert (ScaleR:reserve q p d /\ 28*q+36<=lin3e213_train.gap (p-1)).
 { pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
   unfold reserve,value. lia. }
 set (b:=Z.to_nat (p4 p)).
 assert (EB:Z.of_nat b=p4 p) by (unfold b;pose proof (four_pos p);lia).
 set (t:=f-b).
 assert (J:10<=e) by (unfold e,endHeight;lia).
 assert (Eq:f=b+t).
 { assert (F:(p4 p<=power e)%Z) by (unfold power;rewrite <-p4_eq;apply compare_p4;unfold e,endHeight;lia).
   unfold t. lia. }
 set (s:=endpart b ([S0]^^t *> r)).
 assert (Chain:exists last,point q d B l (trainR (dts p) s) -[tm]->* last /\
    tailState q p d B l s last).
 { destruct p as [|p];[lia|]. replace (S p-1) with p in ScaleR by lia.
   destruct (across_train q p d B l s _ (conj (proj1 ScaleR) (conj Ready eq_refl)) (proj2 ScaleR))
    as (mid & last & Run & _ & Step & Tail).
   exists last. exact (conj (evstep_trans _ _ _ _ Run Step) Tail). }
 destruct Chain as (last & Run & Tail).
 pose proof Tail as (_ & Positive & _).
 destruct (cross_dv q p d B l b ([S0]^^t *> r) last A D ltac:(lia) Tail)
    as (dst & Path & W & N & m & RepW & Len & ->).
 assert (Costs:(12*Z.of_nat e<=V-Z.of_nat b /\ V<=p4 (S e))%Z).
 { pose proof (lin3e214_end.upper _ _ _ A D).
   pose proof (compare_p4 p (p+q) ltac:(lia)).
   pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (four_pos 0).
   unfold V,endValue,dvValue,e,endHeight. rewrite !fourS. lia. }
 destruct (pay_down e V b f J Costs G) as (Room & Cost & Dead).
 assert (RepE:Rep (KE,[0],e,(V-Z.of_nat f)%Z) W (N.of_nat (N.to_nat N+t))).
 { destruct RepW as (E & F & Z0 & Z1). split;[exact E|]. split;[exact F|]. split;[exact Z0|].
   unfold nextV in Z1. unfold V,endValue. lia. }
 destruct (death_E 0 e _ W _ ltac:(lia) RepE ltac:(lia) ltac:(lia) Dead l m r)
    as (y & Step & Out).
 exists y,(Z.to_nat (gdead e (V-Z.of_nat f))).
 split.
 - unfold endToken. fold e V. unfold gdead,debtR in *. lia.
 - rewrite split_train by lia. unfold endpart. rewrite Eq at 1. rewrite zsplit.
   eapply evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|].
   rewrite Nat2N.id,zsplit in Step. exact Step.
Qed.
End lin3e371_end.
