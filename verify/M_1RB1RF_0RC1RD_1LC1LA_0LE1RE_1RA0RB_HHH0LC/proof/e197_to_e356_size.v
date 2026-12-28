(* 39 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late
 e112_to_e216_room e12_to_e12_place e131_to_f79_base e133_to_e240_wake e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass
 e210_to_e690_price e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e37_to_e127_toti e50_to_e87_run e51_to_z07_low e54_to_e90_res
 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e78_to_e89_e83 e89_to_e701_range e93_to_e191_boundary
 e98_frz0_to_wake e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3e105_skel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e226_normal.
Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e136_gap lin3e93_hd0 lin3e204_room lin3e204_body lin3e82_tok lin3e213_train lin3e214_end
 lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainInput q p V := (4*p4 q-4-2*V-Z.of_nat (6*Lp p))%Z.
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
Import List lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3d31_death lin3e17_any lin3e82_word lin3e17_val lin3e51_wake lin3d0_closure lin3e50_btrain
 lin3e98_train lin3e48_abse lin3e93_sweep.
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
 destruct (abs_anyC [0] ltac:(repeat constructor) (dtsN p) _ _ Nw HA)
    as (Y & j & LY & EY & _ & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro U;rewrite U in LY;cbn in LY;destruct H;(clear - H H0 LY Lz;lia)) HC ltac:(clear - EY HB;lia))
    as (X & k & LX & EX & B).
 exists X,(k+j+a). split;[unfold trainExit;lia|]. split.
 - unfold trainResult. rewrite EX,EY,Ez. reflexivity.
 - intros l n r. eapply evstep_trans;[apply P|]. rewrite <-dts_dtsN.
   eapply evstep_trans;[exact (A l (3*a+n) (Db *> r))|].
   replace (3*(k+j+a)+n) with (3*k+(3*j+(3*a+n))) by (clear;lia). exact (B l _ r).
Qed.
End lin3e226_train.

Module lin3e240_guard.
Import List lin3k_phi lin3e38_lvk lin3e240_wake lin3e136_gap lin3e213_train lin3e213_contact lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales4 q p := (10<=p /\ p+3<=q<=3*p)%nat.
Definition within4 q I := 8<=I /\ 2*I<=3*p4 q.
Lemma wake_space q p : scales4 q p ->
 Z.of_nat (wakeCost q)+100<=p4 p /\ 64*p4 p<=p4 q /\
 Z.of_nat (6*Lp p)=8*p4 p-2.
Proof.
 intros (H & D). pose proof (scale_square p H).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as A. rewrite !fourS in A.
 pose proof (p4_Lp p) as B. rewrite fourS in B.
 split;[|lia].
 unfold wakeCost. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,<-mf_Z. unfold mfZ.
 assert (Z.of_nat q<=3*Z.of_nat p) by lia. nia.
Qed.
Theorem wake_guards q p I : scales4 q p -> within4 q I ->
 p4 q<=2*wakeV q p I /\ wakeV q p I<=4*p4 q.
Proof.
 intros H M. destruct (wake_space _ _ H) as (A & B & D).
 unfold wakeV,wakeF,within4 in *. lia.
Qed.
Lemma wake_band q D : (10<=q)%nat -> p4 q<=2*D -> 2*D<3*p4 q ->
 within4 q (value q D).
Proof.
 intros Q L U. pose proof (base_range q).
 pose proof (p4_lin q ltac:(lia)) as B. rewrite <-p4_eq in B.
 unfold within4,value. lia.
Qed.
End lin3e240_guard.

Module lin3e240_train.
Import List lin3e213_train lin3e240_guard lin3e240_wake lin3e116_abs lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition phase4 q I : sst := (KE,[0%nat],q,I).
(* A train of p pairs multiplies by P = 4^p. Its shortfall
   from exact multiplication is between zero and P^2. *)
Lemma train_limits q p I :
 scales4 q p ->
 ordinary KE q I p /\ bres (trv p I)=2%nat /\
 p4 p*(I-p4 p) <= trv p I <= p4 p*I.
Proof.
 intro H. destruct (wake_space _ _ H) as (A & B & D).
 unfold wakeCost in A. split.
 - left. split;[reflexivity|]. right. rewrite <-p4_eq. lia.
 - split;[destruct p;[destruct H;lia|apply bres_trv]|].
   assert (F:4<=p4 p) by lia. clear - F.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) F) as X. ring_simplify in X.
   pose proof (trv_formula p I) as E.
   ring_simplify in E. split;ring_simplify;lia.
Qed.
End lin3e240_train.

Module lin3e240_finish.
Import List lin3e82_word lin3e93_frz lin3e107_cfold lin3e240_wake lin3e17_val lin3e213_train lin3e240_guard lin3e116_abs lin3e240_train lin3e214_end
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition trainValue4 q p I := trv p (wakeV q p I).
Definition out4 q p g I : sst :=
 (K1,[0%nat],(2+(p+q))%nat,16*trainValue4 q p I+16-Z.of_nat g).
Lemma awake_train q p I :
 scales4 q p -> 8<=I -> 0<=wakeV q p I -> 0<=trainValue4 q p I ->
 wake_step [] q I p=Some (awake q p I) /\
 vtrain (awake q p I) (dtsN p) = Some (phase4 (p+q) (trainValue4 q p I)).
Proof.
 intros H L M T. destruct (wake_space _ _ H) as (A & _ & D). split.
 - apply wake_paid;[destruct H;lia|exact L|lia|exact M].
 - exact (train_ends _ [0%nat] _ _ _ (proj1 (train_limits _ _ _ H)) T).
Qed.
Lemma behind4 q p I g :
 vtrain (awake q p I) (dtsN p) = Some (phase4 (p+q) (trainValue4 q p I)) ->
 bres (trainValue4 q p I)=2%nat -> 0<=trainValue4 q p I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros T B A. pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4,lval. rewrite B. cbn [hv].
   match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
(* A plain frozen word has the same exit at both incoming bands.
   Only a positive wake and a small fraction of the output width
   are needed before the final step. *)
Definition plain_ready q p I := 8<=I /\ p4 q<=16*wakeV q p I.
Lemma ready4 q p I : scales4 q p -> within4 q I -> plain_ready q p I.
Proof.
 intros H M. destruct (wake_guards _ _ _ H M). pose proof (four_pos q).
 split;[exact (proj1 M)|lia].
Qed.
Lemma plain_bounds q p I : scales4 q p -> plain_ready q p I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=32*J /\ J<=4*p4 (p+q).
Proof.
 intros H (A & L) J.
 assert (U:wakeV q p I<=4*p4 q) by (unfold wakeV,wakeF;lia).
 destruct (wake_space _ _ H) as (_ & D & _).
 destruct (train_limits _ _ (wakeV q p I) H) as (_ & R & T).
 split;[exact R|]. rewrite p4plus. unfold J,trainValue4.
 pose proof (four_pos p). nia.
Qed.
End lin3e240_finish.

Module lin3e240_pass.
Import List lin3r_rules lin3e98_frz0 lin3e107_cfold lin3e240_wake lin3e213_contact lin3e213_train lin3e240_guard lin3e240_finish lin3e77_real lin3m2_ahalf
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition left4 q p D B :=
 holding (out4 q p 0 (value q D)) (B+length (fzBL p (Nfz p))).
Theorem pass4 q p D B l r c :
 scales4 q p -> plain_ready q p (value q D) ->
 holding (KE,[],q,value q D) B l (WOv (S p) *> [S0]^^(Nfz p) *> r) c ->
 exists dst, c -[tm]->* dst /\
 left4 q p D B l r dst.
Proof.
 intros H M R. destruct (plain_bounds _ _ _ H M) as (B2 & T & _).
 pose proof (four_pos (p+q)). pose proof (four_pos q).
 destruct M as (A & L).
 destruct (awake_train _ _ _ H A ltac:(lia) ltac:(lia)) as (E & V).
 assert (P:1<=p) by (destruct H;lia).
 pose proof (finish_word _ _ _ _ _ _ _ (wake_plain p [] q _ 0 _ P E)
   (behind4 q p _ 0 V B2 ltac:(lia))) as Run.
 rewrite Nat.add_0_r in Run. rewrite WOv_fzB in R by exact P.
 exact (pass_word _ _ _ _ B l r _ Run R).
Qed.
End lin3e240_pass.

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

Module lin3e360_gap.
Import lin3e35_kap lin3e36_res lin3e136_gap lin3e205_turn lin3e205_collision lin3e205_fall lin3e205_pair lin3e208_gaps lin3e197_turn lin3e216_room
 lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseE ka := 2*P0K ka+3.
Definition startCost ka := p4 (S (S (PbK ka))).
Lemma shift_gap ka i c v :
 3<=ka -> i<=i0K ka -> c<=4 -> (startCost ka<=Z.of_nat v)%Z ->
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
 3<=ka -> i<=i0K ka -> c<=4 ->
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

Module lin3e212_bill.
Import List lin3r_rules lin3t_round lin3k_phi lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3e35_cst
 lin3e82_word lin3m2_ahalf lin3e196_spill lin3e196_short lin3e196_born lin3e107_cons lin3c3_marker lin3e197_bounds lin3e93_sweep lin3e205_turn
 lin3e205_arrival lin3e205_pair.
Local Open Scope nat_scope.
Lemma bill ka i u c X n :
 3<=ka -> i<=i0K ka ->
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
 destruct (fresh_E ka (S i) H ltac:(lia)) as [L E]. fold Y q in L.
 pose proof (lin3e35_cst.cellsW_le Y).
 pose proof (lin3e35_cst.cellsW_le (blk q (Lp q-1))) as B. rewrite blk_len in B.
 pose proof (token_bound ka (S i) H ltac:(lia)).
 pose proof (first_room ka (S i) H ltac:(lia)). pose proof (first_room ka i H ltac:(lia)).
 pose proof (gap_range ka i H J). unfold slack,costE,q,PbK in *. lia.
Qed.
Theorem metered ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J [U B]. destruct (pair_from ka i u H J U) as (c & X & n & C & M & L & E & P).
 exists c,X,n. repeat (split;[assumption|]). split;[exact (bill _ _ _ _ _ _ H J B P)|].
 intros l r. eapply progress_evstep_trans;[exact (proj1 (turn ka i u l r H J U))|apply P].
Qed.
End lin3e212_bill.

Module lin3e360_lower.
Import lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e36_ar lin3e196_short lin3e17_val lin3e205_arrival lin3e89_arr lin3e91_irr
 lin3e213_train lin3e360_gap lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cost_lead ka i a : (3<=ka)%nat -> (i<=i0K ka)%nat ->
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

Module lin3e226_descent.
Import Individual62 ES_v3 List Arith NArith ZArith Lia lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e17_any lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e136_d1 lin3e197_span lin3e90_inv lin3e38_lvk lin3e98_train lin3e213_train lin3e216_room lin3e226_train lin3e93_sweep
 ListNotations.
Local Open Scope nat_scope.
Lemma train_floor q p V : spanOK q p V ->
 (12*Z.of_nat (trainExit q p) <= trainResult q p V)%Z.
Proof.
 intros (P & (Q & L) & T & B).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A. rewrite !fourS in A.
 set (c:=(12*Z.of_nat (trainExit q p))%Z).
 assert (I:(p4 p+c<=trainInput q p V)%Z) by (unfold trainInput,c,trainExit;lia).
 rewrite p4_eq in I.
 destruct (AnyE_dts2 p _ 0%N c ltac:(reflexivity || lia) ltac:(unfold c;lia) I) as (_ & Z & _).
 unfold trainResult. unfold c in *. lia.
Qed.
Definition exitCost e E := (E + p4 (S e) + 8*Z.of_nat (Lp (e-1)) + 8)%Z.
Definition exitToken e E X n :=
 (Z.of_nat (n + cl K1 [0%nat] X) + E + p4 (S e) - 4*Z.of_nat e - 4)%Z.
Theorem train_descent e E X g :
 5<=e -> length X=e -> Ew X=E ->
 (12*Z.of_nat e<=E)%Z -> (32*p4 e<=Z.of_nat g)%Z ->
 forall l n r, exists y b,
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^g *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r) /\
 Z.of_nat y = exitToken e E X n /\ (p4 e<=Z.of_nat y)%Z /\
 Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\ (16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros Q L V F H l n r.
 pose proof (Ew_ub X) as U. rewrite L,V,<-p4_eq,fourS in U.
 pose proof (lin3e38_lvk.p4_lin e Q) as P. rewrite <-p4_eq in P.
 pose proof (p4_Lp (e-1)) as A. replace (S (e-1)) with e in A by lia.
 assert (M:(16*p4 e<=Z.of_nat g-exitCost e E)%Z) by (unfold exitCost;rewrite fourS;lia).
 set (I:=(E-Z.of_nat g)%Z).
 assert (T : Rep (K1,[0],e,I) X (N.of_nat g)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,I. cbn [hv]. lia. }
 unfold exitCost in M.
 destruct (lin3e136_d1.death_1 0 e _ _ _ ltac:(lia) T ltac:(unfold I;lia) ltac:(lia)
   ltac:(unfold gdead,I;lia) l n r) as (y & R & C).
 rewrite Nat2N.id in R.
 exists y,(Z.to_nat (gdead e I)). split.
 - replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in R by lia. exact R.
 - unfold exitToken,I,exitCost,gdead in *. rewrite fourS in *. lia.
Qed.
End lin3e226_descent.

Module lin3e360_pair.
Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e205_arrival lin3e205_pair
 lin3e208_value lin3e197_span lin3e226_descent lin3e356_width lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition offsetE ka i c :=
 (Z.of_nat (gap4 ka i (Z.to_nat (startCost ka)) c)-startCost ka)%Z.
Definition sentE ka i c :=
 (Z.of_nat (pair_width ka i) - offsetE ka i c + arriveV ka i +
    p4 (S (baseE ka)) - 4*Z.of_nat (baseE ka) - 7)%Z.
Definition leftE ka i c v :=
 (Z.of_nat v+offsetE ka i c-exitCost (baseE ka) (arriveV ka i))%Z.
Theorem early_descent ka i v :
 3<=ka -> i<=i0K ka -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists c y b, birth_cost (P0K ka) c /\ c<=4 /\
 (Z.of_nat y=sentE ka i c /\ p4 (baseE ka)<=Z.of_nat y)%Z /\
 (Z.of_nat b=leftE ka i c v /\ 16*p4 (baseE ka)<=Z.of_nat b)%Z /\
 forall l r, input ka i v l r -[tm]->+
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind (baseE ka) b (mk6 *> r)).
Proof.
 intros H J V.
 pose proof (proj1 (deep_gap ka i 0 v H J ltac:(lia) V)) as D.
 destruct (lin3e205_pair.pair ka i v H J D) as (c & X & n & B & C & L & E & Run).
 pose proof (proj2 (deep_gap ka i c v H J C V)) as Gap.
 pose proof (shift_gap ka i c v H J C D) as Shift. cbv zeta in Shift.
 pose proof (arrival_width _ _ _ _ _ _ Run) as A.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (high_value ka i H J).
 pose proof (train_descent (baseE ka) (arriveV ka i) X (gap4 ka i v c)
   ltac:(unfold baseE;lia) L E ltac:(unfold baseE;lia) Gap) as T.
 destruct (T 0inf n 0inf) as (y & b & _ & Y & Lo & R & Low).
 exists c,y,b. split;[exact B|]. split;[exact C|].
 split;[split;[unfold sentE,offsetE;unfold exitToken in Y;lia|exact Lo]|].
 split;[split;[unfold leftE,offsetE;lia|exact Low]|].
 intros l r. eapply progress_trans;[exact (Run l r)|].
 destruct (T l n (mk6 *> r)) as (z & j & Path & Z & _ & K & _).
 replace y with z by lia. replace b with j by lia. exact Path.
Qed.
End lin3e360_pair.

Module lin3e483_uniform.
Import lin3e35_kap lin3e360_pair lin3e9_unit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition early_amount ka i := sentE ka i (cQ (S (P0K ka))).
End lin3e483_uniform.

Module lin3e360_head.
Import lin3e35_kap lin3e36_res lin3e38_lvk lin3e205_arrival lin3e208_gaps lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e197_turn
 lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e360_lower lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma offset_upper ka i c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> (c<=4)%nat ->
 offsetE ka i c<=4000*p4 (P0K ka).
Proof.
 intros H J C.
 assert (A:Z.of_nat (Z.to_nat (startCost ka))=startCost ka).
 { unfold startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat (Z.to_nat (startCost ka))<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train ka i _ c H J C U) as G.
 unfold offsetE. rewrite fourS in G. lia.
Qed.
Lemma leading_diff ka i a :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 480000*p4 (P0K ka) - 90*pZ ka - 210 <=
 15*(arriveV ka i+p4 (S (baseE ka)))-bA15 ka a.
Proof.
 intros H J I. pose proof (cost_lead ka i a H J I) as L.
 pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (A:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact H. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (P0K ka)) ltac:(lia) L) as T.
 unfold bA15. rewrite A,V. ring_simplify in T. ring_simplify. lia.
Qed.
Definition creditA ka i a c := sentE ka i c-2-roomK ka a-bA15 ka a/15.
Theorem first_paid ka nn i a c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 fitsK ka nn -> (a+2<=nn)%nat -> (c<=4)%nat ->
 25000*p4 (P0K ka)<=creditA ka i a c.
Proof.
 intros H J I F A C.
 pose proof (leading_diff _ _ _ H J I) as B.
 pose proof (offset_upper _ _ _ H J C).
 pose proof (low_room ka nn a H F A) as R. rewrite fourS in R.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold creditA,sentE. unfold baseE,pZ in *. lia.
Qed.
End lin3e360_head.

Module lin3e364_width.
Import lin3r_round lin3e36_res lin3b1_jump lin3e78_old lin3e35_cst lin3r_count.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma stack_length L : Forall (le 2) L -> rl (lin3r_count.dec L)=kc L.
Proof.
 intro H. induction H as [|x l X _ IH];[reflexivity|].
 cbn [lin3r_count.dec kc]. rewrite rl_app,IH. unfold Dt.
 destruct (Nat.eqb_spec x 2);[change (rl [T0]) with 3%nat;lia|].
 rewrite rl_app,rl_rep. change (rl [T1]) with 4%nat. lia.
Qed.
End lin3e364_width.

Module lin3e354_saved.
Import lin3k_phi lin3d31_child lin3e17_any lin3e196_short lin3e15_psi lin3s7_blk lin3c9_glue lin3s_frame lin3e204_digits.
Local Open Scope nat_scope.
Theorem saved_cells q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) ->
 exists W, length W=S q /\ Ew W=(4*V+4)%Z /\
    (cellsW W=cellsW X+N.of_nat h)%N /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros (_ & L & P & D & _ & H) U T.
 destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 pose proof (digits _ _ _ _ _ _ _ _ _ P T R) as J.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _ & Cells).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o. exists (Y++[lastP h]). split;[rewrite length_app; cbn [length];lia|].
 split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - split.
   + rewrite cellsW_app'.
     assert (Size:(b2n (2<=?h)%nat+cellsW [lastP h]=N.of_nat h)%N).
     { destruct h as [|[|[|[|h]]]];try reflexivity;lia. }
     change (cellsW Y+0=cellsW X+b2n (2<=?h)%nat)%N in Cells. lia.
   + rewrite dg_app. change (c7toks (keyE h) b ++ K = lin3k_phi.stk ([1]++(dg Y++dg [lastP h]))).
   rewrite stk_join, stk_join, <- app_assoc. cbn [bitN] in J.
   destruct h as [|[|[|[|h]]]];try lia;
    cbn [lastP dg pdig keyE c7toks lin3k_phi.stk map rev app Nat.leb bitN] in J |- *;
    rewrite ?Nat.add_0_r,?Nat.add_1_r in J; rewrite J; reflexivity.
Qed.
End lin3e354_saved.

Module lin3r5_chain.
Import List lin3k_phi.
Local Open Scope nat_scope.
Lemma Lp_S p : Lp (S p) = 4 * Lp p + 1.
Proof. reflexivity. Qed.
Local Open Scope N_scope.
End lin3r5_chain.

Module lin3e357_left.
Import lin3r_round lin3k_phi lin3d26_debris lin3d27_death lin3d31_child lin3b1_jump lin3e196_short lin3c9_glue lin3s_frame lin3d0_closure
 lin3e106_width lin3e356_saved lin3e354_saved.
Local Open Scope nat_scope.
Lemma stk_len ds : lsLen (lin3k_phi.stk ds)=rl (enc ds).
Proof.
 induction ds as [|a ds IH];[reflexivity|].
 change (lsLen (lin3k_phi.stk ds++[a+2])=rl (lin3k_phi.dt a++enc ds)). rewrite lsLen_app,rl_app,IH.
 cbn [lsLen]. destruct a;[change (rl (lin3k_phi.dt 0)) with 3;lia|]. cbn [lin3k_phi.dt]. rewrite rl_app,rl_rep.
 change (rl [T1]) with 4. lia.
Qed.
Lemma parent_len q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (enc (dg X++[0]))=Some (2::b::K) ->
 lsLen (c7toks (keyE h) b++K++[0;3+n])=B+7.
Proof.
 intros H A T. destruct (saved_cells _ _ _ _ _ _ _ _ H A T) as (U & L & _ & C & E).
 pose proof (saved_width _ _ _ _ _ _ U H L C) as W.
 rewrite app_assoc,E,lsLen_app,stk_len.
 change (rl (enc (1::dg U))) with (4+rl (enc (dg U))).
 change (3+n+(5+rl (enc (dg U)))=B+6) in W. cbn [lsLen]. lia.
Qed.
Definition shed p := lin3d26_debris.dstk (Mdeath p 2).
Lemma shed_four p : (Z.of_nat (lsLen (shed p)) mod 4=0)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 unfold shed in *. rewrite Mdeath_cons. cbn [lin3d26_debris.dstk].
 rewrite lsLen_app. cbn [lsLen]. rewrite lin3r5_chain.Lp_S. lia.
Qed.
End lin3e357_left.

Module lin3e484_packet.
Import lin3k_phi lin3e13_turn lin3b1_jump lin3r20_round lin3e82_word lin3r20_jumpc lin3e21_reg lin3d14_kappa lin3s7_blk lin3e356_width lin3e136_gap
 lin3e19_head lin3e19_can lin3e19_land lin3e21_pass lin3e106_width lin3e357_left lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma packet_cells (h n:nat) w : NF w -> (h<=1)%nat ->
 lsLen (packetK (n,chW h w))=(6*length w+15+N.to_nat (cellsW w)+h+n)%nat.
Proof.
 intros F H. unfold packetK,chK,chD. cbn [snd fst].
 rewrite lsLen_app,stk_len. unfold chW. rewrite dg_rp by assumption.
 rewrite rl_enc. cbn [length dsum lsLen]. rewrite !length_app,!dsum_app.
 pose proof (rl_dg w) as D. rewrite rl_enc in D.
 cbn [length dsum]. rewrite length_app,dsum_app. cbn [length dsum]. lia.
Qed.
Lemma digit_price p (y:N) :
 (y mod 4=0 -> y<2*4^N.of_nat (S p) ->
 let w:=lowW y p in let h:=hOf p y in
 3*(valW w+offO p h)=y+sD w+2+h)%N.
Proof.
 intros M H w h. destruct (lin3e19_can.dec_val p y M H) as [D V].
 pose proof (T_rel w) as T. pose proof (Lp_Z p) as L. rewrite <-p4_Zr in L.
 fold h w in D,V. unfold offO,offR. cbn [isOdd levF].
 unfold hvO in V. destruct D as [D|D];rewrite D in V |- *;
   rewrite ?LpN_eq;cbn [N.eqb Pos.eqb];lia.
Qed.
Lemma count_packet p (y:N) :
 (y mod 4=0)%N -> (y<2*4^N.of_nat (S p))%N ->
 (Z.of_N y+6*Z.of_nat p+10<=2*p4 (S p)) ->
 let w:=lowW y p in let h:=hOf p y in
 let n:=(3+(3*N.to_nat (lin3e21_pass.s0N p-(valW w+offO p h))+2))%nat in
 Z.of_nat (lsLen (packetK (n,chW (N.to_nat h) w)))=
 4*Z.of_nat p+10+2*p4 (S p)-Z.of_N y.
Proof.
 intros M U A w h n.
 pose proof (digit_price p y M U) as V.
 destruct (lin3e19_can.dec_val p y M U) as [D _]. fold h w in D,V.
 pose proof (NF_lowW y p) as F. fold w in F.
 pose proof (lowW_length y p) as L. fold w in L.
 pose proof (lin3s7_cells.cellsW_sD w) as X. rewrite (nfrz_NF _ F),L in X.
 pose proof (lin3r14_win.sD_NF_bnd w F) as T. rewrite L in T.
 pose proof (p4_Lp p) as Q. rewrite packet_cells by (assumption || lia).
 rewrite L. unfold n, lin3e21_pass.s0N. rewrite LpN_eq. lia.
Qed.
End lin3e484_packet.

Module lin3e484_width.
Import lin3t_round lin3k_phi lin3e13_turn lin3e16_res lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3b1_jump
 lin3e82_word lin3e36_ar lin3e196_spill lin3e196_short lin3s7_blk lin3e356_width lin3e106_width lin3e364_width lin3e89_arr lin3e484_packet
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma signal ka i : (3<=ka)%nat ->
 strength ka i=2*Z.of_N (GK ka i)+6*pZ ka+14.
Proof.
 intro K. unfold strength. rewrite (o_sZ ka i K),(GKZ ka K).
 unfold Gz,pZ. pose proof (PZ ka K). ring_simplify. lia.
Qed.
Theorem generated_width ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 Z.of_nat (lsLen (packetK (lin3e78_old.chk ka i)))=Z.of_N (GK ka i)+7*pZ ka+21.
Proof.
 intros K J. pose proof (fresh_bounds ka i K J) as F.
 pose proof (signal ka i K) as A.
 set (y:=(Cn (P0K ka)-GK ka i)%N).
 assert (E:2*Z.of_N y+strength ka i+8=4*p4 (S (P0K ka))).
 { unfold y,strength. rewrite (o_YZ ka i K J),p4_eq,(WWZ ka K). ring. }
 assert (L:Z.of_N y+6*Z.of_nat (P0K ka)+10<=2*p4 (S (P0K ka)))
  by (unfold PbK in F;lia).
 pose proof (count_packet (P0K ka) y (divisible ka i K J) (o_lt ka i K J) L) as C.
 unfold lin3e78_old.chk,nk,Wk,wk,hk,Yk. rewrite (gk_GK ka K 0 i).
 replace (0+i)%nat with i by reflexivity. fold y. rewrite C. unfold pZ in *. lia.
Qed.
Lemma packet_round W B : rnd W=(B,false,true) ->
 (lsLen (chK W)+2=6*length B+N.to_nat (cellsW B)+8)%nat.
Proof.
 intro R. pose proof (lin3k_phi.bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
 rewrite R in T. cbn [app addLast] in T. apply roundT_cells in T.
 change (rl (chX W)+tlen tE+4=rl (regP [] B)+tlen tE+3)%nat in T.
 rewrite chX_dec,rl_regP in T by reflexivity.
 change (S (rl (lin3r_count.dec (chK W)))+tlen tE+4=
 6*length B+N.to_nat (cellsW B)+8+hc []+tlen tE+3)%nat in T.
 rewrite (stack_length _ (chK_ge2 W)) in T.
 change (kc (chK W)) with (lsLen (chK W)) in T. cbn [hc rl rtl] in T. lia.
Qed.
Lemma bridge_size ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 bridgeGap ka i=strength ka i+Z.of_N (GK ka i)+3*pZ ka+11.
Proof.
 intros K J. pose proof (packet_round _ _ (birth ka i)) as A.
 pose proof (generated_width ka i K J) as W. unfold packetK in W.
 rewrite lsLen_app in W. cbn [lsLen] in W.
 rewrite (proj1 (fresh_E ka i K J)) in A.
 unfold bridgeGap,sent,token,PbK,pZ in *. lia.
Qed.
Lemma pre_value ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 atV ka i=29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Proof.
 intros K J. unfold atV. rewrite (bridge_size ka i K J), (signal ka i K),(signal ka (S i) K).
 pose proof (gk_GK ka K i 1) as A. cbn [gk] in A. rewrite Nat.add_1_r in A.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold dZK. lia.
Qed.
End lin3e484_width.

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
Import lin3e17_val lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e359_turn lin3e93_sweep.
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
 assert (T:100*p4 z<=trv z V<=2*p4 (z+q)-100*p4 z).
 { rewrite p4plus. apply (train_margin _ _ V);[lia|lia|apply trv_formula]. }
 split.
 - apply train_ends;[right;exact (conj eq_refl B)|lia].
 - split;[destruct z;[lia|apply bres_trv]|exact T].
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
 destruct (lin3f79_base.vobjXC_ok _ (OA (dtsN (2*p)) (N.of_nat b)) _ C W G R l j r)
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

Module lin3e371_end.
Import List lin3r_rules lin3r_round lin3c3_marker lin3e38_lvk lin3e82_tok lin3e216_room lin3e214_end lin3e213_train lin3e213_contact lin3e203_ret
 lin3e213_pair lin3e136_gap lin3e359_return lin3e93_sweep.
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
 set (b:=Z.to_nat (p4 p)).
 set (t:=f-b).
 assert (J:10<=e) by (unfold e,endHeight;lia).
 assert (Eq:f=b+t).
 { assert (F:(p4 p<=power e)%Z) by (unfold power;rewrite <-p4_eq;apply compare_p4;unfold e,endHeight;lia).
   unfold t. lia. }
 set (s:=endpart b ([S0]^^t *> r)).
 destruct (run_markers q p d B l s ltac:(lia) Q (or_introl L) Ready) as (last & Run & Tail).
 pose proof Tail as (_ & Positive & _).
 destruct (cross_dv q p d B l b ([S0]^^t *> r) last A ltac:(lia) ltac:(pose proof (price _ _ A);lia) Tail)
    as (dst & Path & W & N & m & RepW & Len & ->).
 assert (Costs:(12*Z.of_nat e<=V-Z.of_nat b /\ V<=p4 (S e))%Z).
 { pose proof (lin3e214_end.upper q p d A ltac:(lia)).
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
 3<=ka -> i<=i0K ka -> c<=4 ->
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
 3<=ka -> i<=i0K ka -> c<=4 ->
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
 15*t=15*z*(4*i+6-2*(4*z)+2)-8*z*z-22 ->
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
 pose proof (before_train ka (S (S i)) u b H ltac:(lia) B U) as F.
 pose proof (high_value ka (S (S i)) H ltac:(lia)) as A.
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
 destruct (lin3f79_base.vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat h)) _ T _ _ M l n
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

Module lin3e398_chain.
Import List lin3e371_end lin3e213_train lin3e213_contact lin3e359_return lin3e214_end lin3e240_guard lin3e93_sweep.
Local Open Scope nat_scope.
Lemma debt_nonnegative q p d :
 scales4 q p -> (2*d<3*p4 q)%Z ->
 (0<=debtR (endHeight q p) (endValue q p d))%Z.
Proof.
 intros (P & Scale) D.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p d ltac:(lia) ltac:(pose proof (four_pos q);unfold value;lia)) as U.
 pose proof (four_pos (p+q)). pose proof (four_pos (S (endHeight q p))).
 unfold debtR,endValue,dvValue. lia.
Qed.
End lin3e398_chain.

Module lin3e197_guard.
Import lin3k_phi lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span
 lin3e72_ind lin3e69_lci lin3e65_const lin3e91_chain lin3e121_lev lin3e79_room lin3e22_chk lin3e69_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma threshold_positive n : 0 <= thrD n.
Proof.
 pose proof (thr_ge n). pose proof (thrD_ge n).
 assert (J : 0 <= tAS n).
 { unfold tAS. destruct (Nat.even n) eqn:E.
   - destruct (lin3e72_join.memo_seq_closed n) as (_ & V & K & _).
     pose proof (tA_lb (S n) _ ltac:(lia) V K). nia.
   - exact (tA_pos _ 0%N E). }
 unfold cFS,LN_,aL in *. rewrite LpN_eq in *.
 pose proof (lin3e137_cnt.pow4_lin (S (lin3e56_memo.lp (seqL (S n))))).
 pose proof (Lp_Z (lin3e56_memo.lp (seqL (S n)))). lia.
Qed.
Definition minGap n :=
 let p := P0K (S (S n)+2) in
 10 * Z.of_nat (Lp p) - 4 - lin3d25_comp.Uout p - Kd p.
Lemma regular_gap n a : thrD n <= Z.of_N a ->
 let p := P0K (S (S n)+2) in
 gfar (S n) (Fb0of n a) - 4 - lin3d25_comp.Uout p - Kd p =
 minGap n + (Z.of_N a - thrD n).
Proof.
 intro H. pose proof (proj1 (reg_prem n a H)) as D.
 unfold gfar,Fb0of, gK,thrD,roomNeed,minGap. cbv zeta.
 rewrite Z2N.id by lia. rewrite LpN_eq. lia.
Qed.
Lemma range0 n : let p := P0K (S (S n)+2) in 0 <= minGap n <= 10*Z.of_nat (Lp p).
Proof.
 intros p. pose proof (Kd_nonneg p) as K.
 pose proof (KdU_bnd p ltac:(unfold p,P0K;lia)) as B.
 rewrite LpN_eq in B. unfold minGap. fold p.
 rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN.
 rewrite <- lin3d25_window.UoN_eq in B. unfold lin3d25_window.UoN in B. lia.
Qed.
Lemma toll_floor p G : permit p G -> 10*Z.of_nat (Lp p) < toll p G.
Proof.
 intro H. pose proof (wide_floor p G H) as D.
 unfold toll. rewrite p4_eq. unfold wide.
 replace (S (2*p+1)) with (S p + S p)%nat by lia.
 rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
 pose proof (Lp_Z p). pose proof (Lp_pos p). nia.
Qed.
End lin3e197_guard.

Module lin3e328_base.
Import lin3r_rules lin3r_round lin3w_wipe lin3d26_debris lin3d27_death lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e96_ind lin3e137_cnt lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue lin3e197_span.
Local Open Scope nat_scope.
Lemma stack_base m Fb irr gd R :
 DthAt m Fb irr gd R =
 lin3w_wipe.CHr (resN (Lres m Fb) (List.map (lin3e78_old.chk (S m + 2)) (seq (if irr then 1 else 0) (cntA m irr))))
   (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S m + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Proof.
 unfold DthAt,cntA,Lres. destruct (Nat.even m);reflexivity.
Qed.
Theorem pair_base m b irr gd R :
  DthAt m b irr gd R -[tm]->+ pairAt m irr (Lres m b) gd R.
Proof.
  rewrite (stack_base m b irr gd R). set (L:=Lres m b).
  unfold pairAt. cbv zeta.
  assert (H : 2 <= cntA m irr).
  { pose proof (kL_ge m). unfold cntA. destruct (Nat.even m), irr; lia. }
  destruct (cntA m irr) as [|[|n]]; try lia. replace (S (S n) - 2) with n by lia.
  cbn [seq List.map].
  exact (proj1 (two_chunks (S m + 2) (if irr then 1 else 0)
    (resN L (List.map (lin3e78_old.chk (S m + 2)) (seq (S (S (if irr then 1 else 0))) n)))
    _ ltac:(lia) ltac:(unfold i0K; destruct irr; lia))).
Qed.
Theorem child_base m (irr:bool) :
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  exists X n h b K c, opening_data ka i X n h b K c /\
    forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ opened m irr (Lres m Fb) gd R n h b K c.
Proof.
  intros ka i. assert (A : 3 <= ka) by (unfold ka; lia).
  assert (I : i <= i0K ka) by (unfold i,i0K; destruct irr; lia).
  destruct (reaches_contact ka i A I) as (X & n & h & T & _ & W).
  destruct (spawn ka i X n h A I T) as (b & K & c & U & B & J & H & R1).
  exists X,n,h,b,K,c. split.
  - exact (conj T (conj U (conj B (conj J H)))).
  - intros Fb gd R. pose proof (pair_base m Fb irr gd R) as P.
    eapply progress_trans; [exact P|].
    eapply evstep_progress_trans; [apply W|apply R1].
Qed.
Theorem exit_base m (irr:bool) :
 let ka := S m + 2 in let i := if irr then 1 else 0 in
 exists X n h b K c x Z j, opening_result ka i X n h b K c x Z j /\
   forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ leave m irr (Lres m Fb) gd R n h b K x Z j.
Proof.
  intros ka i. destruct (child_base m irr) as (X & n & h & b & K & c & D & T).
  assert (H : 3<=ka) by (unfold ka;lia).
  assert (I : i<=S (i0K ka)) by (unfold i,i0K;destruct irr;lia).
  pose proof (enabled ka i c H I (proj1 (proj2 (proj2 D)))) as A.
  destruct (child_path _ _ A) as (Z & j & E & B).
  destruct (B 0inf 0inf) as (x & F & _).
  exists X,n,h,b,K,c. exists x,Z,j. split; [exact (conj D (conj F E))|].
  intros Fb gd R. pose proof (T Fb gd R) as S0r. set (L:=Lres m Fb) in *.
  set (l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2)))).
  destruct (B (ls l (c7toks (keyE h) b ++ K ++ [0;3+n])) ([S0]^^gd *> R)) as (y & J & R2).
  assert (x=y) by (unfold drop_spec in *;lia). subst y.
  eapply progress_trans; [exact S0r|exact R2].
Qed.
End lin3e328_base.

Module lin3e208_bill.
Import lin3r_rules lin3r_round lin3w_wipe lin3e107_cfold lin3e136_gap lin3c3_marker lin3e93_sweep lin3e204_marker lin3e204_body lin3e82_tok.
Local Open Scope nat_scope.
Theorem parent_bill q I W G y :
 1<=q -> Rep (KE,[0],q,I) W G -> (16*Z.of_nat q+24<=I)%Z ->
 headroom q+12*S q+2<=y -> (0<=gdead (S q) (postI I y))%Z ->
 forall l n r, exists u, (Z.of_nat u = Z.of_nat (n+cl KE [0%nat] W+N.to_nat G)+4*I+3+p4 (S (S q))-4*Z.of_nat q)%Z /\ (p4 (S (S q)) <= Z.of_nat u)%Z /\
 cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> mk6 *> postY y r) -[tm]->*
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S q) (postI I y) r).
Proof.
 intros A H F B D l n r.
 set (g:=y-2-headroom q).
 destruct (vmkC_ok _ _ _ _ _ (mark _ _ F) H l n ([S0]^^g *> mk6 *> r))
   as (T & U & k & M & R & C).
 assert (P:Rep (KE,[0],S q,postI I y) T (N.of_nat (N.to_nat U+g))).
 { destruct M as (NE & L & K & E). split;[exact NE|]. split;[exact L|].
   split;[exact K|]. unfold postI,g;lia. }
 destruct (death_E _ _ _ _ _ ltac:(exact (le_n_S _ _ A)) P
   ltac:(unfold postI,g;unfold headroom in *;lia) ltac:(unfold g;lia) D l k (mk6 *> r)) as (u & Y & Cost).
 cbn [clS] in C. rewrite Nat2N.id in C. exists u. split;[unfold postI,g in *;lia|]. split;[unfold postI,g,headroom in *;lia|]. rewrite post_split by lia.
 rewrite Nat2N.id in R,Y.
 replace (y-2) with (headroom q+g) by (unfold g;lia).
 rewrite zsplit. rewrite zsplit in Y.
 eapply evstep_trans;[exact R|exact Y].
Qed.
End lin3e208_bill.

Module lin3e208_count.
Import lin3r_rules lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e196_short lin3e107_cons lin3e190_merge lin3c3_marker lin3e197_turn lin3e93_sweep lin3d0_closure lin3e197_span
 lin3e204_marker lin3e204_body lin3e38_lvk.
Local Open Scope nat_scope.
Lemma budget ka i X n h :
 3<=ka -> i<=i0K ka ->
 stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
 (Z.of_nat n<=10*p4 (S (P0K ka)))%Z.
Proof.
 intros A B (_ & _ & _ & _ & H & _).
 unfold atB,full in H. rewrite (cl_P KE [] (fresh ka (S i))) in H by (discriminate || reflexivity).
 destruct (fresh_E ka (S i) A ltac:(lia)) as [L E].
 pose proof (Ew_ub (fresh ka (S i))) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (lin3e35_cst.cellsW_le (fresh ka (S i))) as D. rewrite L in D,H.
 pose proof (gap_range ka i A B). pose proof (token_bound ka (S i) A ltac:(lia)).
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

Module lin3e356_parent.
Import lin3r_rules lin3d31_child lin3e35_kap lin3e36_res lin3e196_short lin3e197_turn lin3c9_glue lin3e197_span lin3e204_digits lin3e204_marker
 lin3e204_room lin3e204_normal lin3e38_lvk lin3e204_end lin3e208_count lin3e213_train lin3e136_gap lin3e208_bill lin3e354_saved lin3e356_saved
 lin3e93_sweep.
Local Open Scope nat_scope.
Theorem parent_sum ka i X n h b K c x Z j y :
 3<=ka -> i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 far_enough ka y ->
 forall l r, exists u, (Z.of_nat u <= 60*p4 (S (P0K ka)))%Z /\ (p4 (S (S (PbK ka))) <= Z.of_nat u)%Z /\
 ((Z.of_nat u mod 4)=(Z.of_nat (atB ka i)+Z.of_nat x+3) mod 4)%Z /\
 resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
 dead ka i x y l u r.
Proof.
 intros A J O H l r.
 destruct (normalize _ _ _ _ _ _ _ _ _ _ _ A J O) as (W & G & k & M & _ & _ & R).
 destruct O as ((Stop & _ & C & Stack & _) & D & _).
 destruct (room ka i c x A J C D) as (Q & L & E & F).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as B. rewrite <-p4_eq in B.
 pose proof (p4_Lp (PbK ka)) as P.
 unfold far_enough in H.
 assert (U:(0<=gdead (S (PbK ka)) (endI ka i x y))%Z).
 { unfold gdead,endI,postI,backI. replace (S (PbK ka)-1) with (PbK ka) by lia.
   rewrite base_scale. lia. }
 unfold back in M.
 destruct (parent_bill _ _ _ _ y Q M ltac:(unfold PbK in *;lia)
   ltac:(unfold headroom;lia) U l (3*k+(3+n)) r) as (u & Exact & Bound & Y).
 exists u. split;[|split;[exact Bound|];split;[|eapply evstep_trans;[apply R|exact Y]]].
 2: {
   destruct (saved_cells _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & Cells & T0).
   rewrite T0 in R. unfold back in R.
   pose proof (normal_sum W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
   pose proof (saved_width _ _ _ _ _ _ S0w Stop LS Cells) as Width.
   rewrite fourS in Exact. unfold debit in L. clear - L Exact Cost Width. lia.
 }
 pose proof (budget _ _ _ _ _ A J Stop) as N.
 destruct (saved _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & T0).
 rewrite T0 in R. unfold back in R.
 pose proof (normal_bill W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
 unfold backI in *. unfold PbK in *.
 rewrite !base_scale in Exact. rewrite base_scale in F.
 pose proof (p4_Lp (P0K ka)). pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as LL. rewrite <-p4_eq in LL.
 lia.
Qed.
End lin3e356_parent.

Module lin3e407_stack.
Import lin3r_rules lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e17_any lin3e107_cfold lin3e196_short lin3e196_born
 lin3e204_marker lin3e205_arrival lin3e205_pair lin3e212_bill lin3e197_bounds lin3e197_span lin3e204_end lin3e359_end lin3e359_walk lin3e359_return
 lin3e356_width lin3e105_skel lin3e197_dash lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tagged (lim:Z*Z) d g :=
 (d<=Z.of_nat g<=fst lim /\ Z.of_nat g mod 4=snd lim)%Z.
Lemma debit_tag lim d g cost budget :
 tagged lim d g -> (0<=cost<=budget)%Z -> (budget<=d)%Z ->
 (cost mod 4=0)%Z ->
 tagged lim (d-budget) (Z.to_nat (Z.of_nat g-cost)).
Proof. unfold tagged. lia. Qed.
Lemma toll_mod p G : (lin3e197_span.toll p G mod 4=0)%Z.
Proof. unfold lin3e197_span.toll,afterE. rewrite p4S'. lia. Qed.
Lemma return_mod q p J : (debtR q (returnV p J) mod 4=0)%Z.
Proof. unfold debtR,returnV,afterDd. rewrite p4S'. lia. Qed.
Definition regular_window_tag m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 tagged lim d g /\
 src -[tm]->+ dead ka 0 x y
 (resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2))))
 u (lin3e197_span.behind (wide p) g R).
Definition regular_four_at_tag m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 tagged lim d g /\
 exists b W n, birth_cost p b /\ b<=4 /\ length W=2*p+3 /\ Ew W=arriveV ka 2 /\
 (Z.of_nat n<=65*p4 (S p))%Z /\
 n+cl K1 [0] W+gap4 ka 2 u b+3=u+pair_width ka 2 /\
 src -[tm]->+ arrival4 ka 2 u b W n (residual m false (Lres m Fb))
 (restE (S (PbK ka)) (endI ka 0 x y) (lin3e197_span.behind (wide p) g R)).
Theorem regular_four_more_tag m Fb R d lim src : 1<=m -> regular_window_tag m Fb R d lim src -> regular_four_at_tag m Fb R d lim src.
Proof.
 intros M (c & x & y & u & g & B & C & D & Y & U & T & G & Run).
 set (ka:=S m+2) in *. assert (I:S 2<=i0K ka) by (clear - M ka;unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));unfold ka in *;lia).
 destruct (lin3e212_bill.metered ka 2 u ltac:(unfold ka;clear - M;lia) ltac:(lia) U) as (b & W & n & A & F & L & V & N & P).
 exists c,x,y,u,g. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact Y|]. split;[exact U|]. split;[exact T|]. split;[exact G|].
 exists b,W,n. split;[exact A|]. split;[exact F|]. split;[exact L|]. split;[exact V|].
 split;[exact N|]. split;[exact (arrival_width _ _ _ _ _ _ P)|].
 eapply progress_trans;[exact Run|]. unfold dead. unfold ka. rewrite (lin3e205_pair.next m false). apply P.
Qed.
End lin3e407_stack.

Module lin3e356_size.
Import lin3k_phi lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e35_cst lin3e19_land lin3e19_can
 lin3e35_hcr lin3s7_blk lin3e106_width lin3e356_width.
Local Open Scope nat_scope.
Definition tokenN P d G i :=
 (3 + (3 * (s0N P - (valW (wk P d G i) + offO P (hOf P (Yk P d G i)))) + 2))%N.
Lemma chunk_length ka i :
 let P:=P0K ka in let d:=dK ka in let G:=GK ka 0 in
 N.of_nat (lsLen (packetK (lin3e78_old.chk ka i))) =
 (N.of_nat (lsLen (chK (Wk P d G i)))+2+tokenN P d G i)%N.
Proof.
 intros P d G. unfold packetK,lin3e78_old.chk. cbn [fst snd].
 rewrite lsLen_app. cbn [lsLen]. unfold nk,tokenN. unfold P,d,G. lia.
Qed.
Definition chunkN ka i :=
 let P:=P0K ka in let d:=dK ka in let G:=GK ka 0 in
 (N.of_nat (lsLen (chK (Wk P d G i)))+2+tokenN P d G i)%N.
Lemma pair_size ka i :
 Z.of_nat (pair_width ka i)=Z.of_N (chunkN ka i+chunkN ka (S i)).
Proof.
 unfold pair_width. rewrite <-nat_N_Z,Nat2N.inj_add,!chunk_length. reflexivity.
Qed.
(* the value from the base-four number of the word, linear in its length *)
Fixpoint dig (a:N) (w:list ps) : N :=
 match w with [] => a | x::v => dig (match x with pD|pDp => N.double (N.double a) | pC => N.succ_double (N.double a)
  | pB|pBp => N.double (N.succ_double a) | pA => N.succ_double (N.succ_double a) end) v end.
Fixpoint rest (w:list ps) : N :=
 match w with [] => 0%N | x::v => (match x with pDp => 0 | pD => 3 | pC => 2 | pBp => 1 | pB => 4 | pA => 3 end+rest v)%N end.
Lemma dig_eq w : forall a, (4*dig a w+rest w=a*(3*LpN (length w)+1)+3*valW w)%N.
Proof.
 induction w as [|x v IH];intro a;[cbn [dig rest valW length LpN];lia|]. cbn [dig rest valW length]. specialize (IH (match x with pD|pDp => N.double (N.double a)
  | pC => N.succ_double (N.double a) | pB|pBp => N.double (N.succ_double a) | pA => N.succ_double (N.succ_double a) end)).
 rewrite LpN_S. revert IH. generalize (LpN (length v)),(valW v),(rest v).
 destruct x;cbn [offp];rewrite ?N.succ_double_spec,?N.double_spec,?N.succ_double_spec,?N.double_spec;intros;lia.
Qed.
Lemma val_dig w : valW w=((4*dig 0 w+rest w)/3)%N.
Proof. rewrite dig_eq,N.mul_0_l,N.add_0_l,N.mul_comm,N.div_mul by discriminate. reflexivity. Qed.
Lemma hOf_shift M e : lin3e19_can.hOf M e=(1-N.shiftr e (N.of_nat (2*S M)))%N.
Proof. unfold lin3e19_can.hOf. rewrite lin3e36_res.pow4_2,<-N.shiftr_div_pow2. reflexivity. Qed.
End lin3e356_size.
