(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk
 e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e229_to_e549_four e232_to_e493_land e259_to_i38_budget e26_to_e485_digits
 e27_to_e28_merge e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e650_to_xv4_visit e687_to_x04_spent e708_to_e709_stage e708_to_x04_series e714_to_x04_gap
 e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form
 e89_to_e701_range e92_to_e509_factor e93_to_e612_life f11_to_f80_f12_child f14_to_v04_gain f14_to_v16_word f15_to_w59_price h94_to_x28_fser
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v16_pinch4.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e712_rest lin3e37_lean lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle
 lin3e224_rear lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3f01_enter lin3e699_guard lin3e478_moves lin3e331_unit lin3e707_train
 lin3f11_child lin3f12_gap lin3e213_train lin3e216_room lin3e123_tg lin3f13_dead lin3e93_sweep lin3f14_child lin3e709_walk lin3e707_token
 lin3e707_cost lin3e223_place lin3e20_zone lin3h96_walk lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append
 lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res
 lin3e758_meter lin3i03_meter lin3i03_front lin3f14_gap lin3f15_child lin3f16_price.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Theorem met_four_dead n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 Nat.even m=false -> leftCount m=2 -> 6<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists s mm,carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  (64<=qq /\ qq+4*PK k+16<=lin3e707_train.ceiling k) /\ t=S (S d) /\
  passedM (lin3i08_pass.startMeter m Fb) m b qq 3 (olderRuns k cr (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k u b j d Ev Two K7 Room Room2 Last Stop Ar U4 TD Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by lia.
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR). fold j d in HR.
 exists s,mm. split;[exact CD|]. cbv zeta.
 pose proof (stop_exact k q K7 Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 set (w:=produced k j d) in *.
 set (Rr:=olderRuns k (cycleRear k j d (lowerGap k j d (bigToken s mm))) (trailRuns (previousGaps k q) rear)) in *.
 assert (Hg':g=L6K k) by (rewrite Hg;apply six_gap).
 assert (Pay:(L6K k<=g)%N) by (rewrite Hg';lia).
 destruct (lin3f11_child.four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm).
 fold m k u in Ser,Sm.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & _ & _).
 replace (18+4*q+3) with h in A4,Xa by (clear - Hg Hg' Hh k; lia). rewrite <-Ea in A4,Xa.
 assert (N:2*h+4<=cntA m false) by (clear - Hg Hg' Hh Room2 k m; lia).
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;(clear;lia)). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;(clear;lia)).
 assert (R8:rOK 8) by (unfold rOK;(clear; lia)).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear; lia)).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by (clear - Big Cs Sm T1 k m u; lia). assert (Tb:t<=P0K k) by (clear - Big Cs Ht Room2 k m; lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - H k u; lia). }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - k; lia). }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k; lia)).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by (clear - k; lia).
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:((clear - Big Sz k q0; lia)) ltac:((clear - Big Cl PKe Sz k q0; lia)) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:((clear - Big PKe Sz k q0; lia)) ltac:((clear - Big Cl PKe Sz k q0; lia)) F1) as (d2 & V2 & F2).
 destruct (lin3i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:((clear - Big PKe Sz k q0; lia)) ltac:((clear - Big Cl Cs Ht Mu PKe Room2 Sz k m q0 u; lia)) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 change (lastSide true u) with b in Lv,I.
 clear Hg. subst g.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (gap_trainR 8 k b w1 xs (L6K k) d3 R8 K ltac:((clear - Big PKe Sz U4 Wl k m q0 u; lia)) ltac:(destruct b;(first [clear - Big Cl Cs Ht I Mu PKe Room2 Sz Wl k m q0 u; lia | clear - Big Cl Cs Ht I Mu PKe Room2 Sz k m q0 u; lia | lia])) Bx
   (proj1 (last_gap k K)) Lv) as (d4 & V4 & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K k)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+4=q0+PK k+2+5+u*(PK k+3)+t) by (unfold q2;destruct b;(clear - I k q0 u; lia)).
 assert (C2:q2+PK k+1<=lin3e707_train.ceiling k) by (clear - Big Cl Cs Ht Mu PKe Q2 Room2 Sz k m q0 q2 u; lia).
 pose proof (small_cost (P0K k) (q2+PK k) ltac:((clear - Big k; lia)) ltac:(unfold lin3e707_train.ceiling in C2;(clear - C2 k q2; lia))) as Sc.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - Big PKe k; lia). }
 assert (Y64:(64<=p4 (upperP k))%Z) by (clear - B1 B2 Up k; lia).
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by (clear - k; lia).
   rewrite !p4_addZ. reflexivity. }
 pose proof (compare_p4 (sizeM k) (upperP k) ltac:(unfold sizeM,PEof,upperP,Pnx;(clear - Big PKe k; lia))) as Us.
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;(clear - B1 B2 k; lia)).
 destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:((clear - Big Ht Last PKe Q2 Sz U4 Ub Wl b k m q0 q2 u; lia)) C2 Cc Y64
   (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Sz U4 Wl b k m q0 q2 u; lia)))
   ltac:(rewrite nat_N_Z;(clear - AA B1 B2 G1 G2 G3 S4 Sc Us Y64 k q2 w; lia)) Af) as (e & E5 & Me).
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). (clear - G3 X w; lia). }
 rewrite Wr in Me.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (wordM_law _ _ _ _ E5))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-(dead_render k w Rr),<-!markers,<-(Eq (trainRuns (PK k) w Rr)) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J),HR in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)),(q2+PK k+(if b then 2 else 3)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;(clear - Q2 k q0 q2 u; lia)|]. split;[destruct b;(first [clear - Big C2 Cl Cs Ht Last Mu PKe Q2 Room2 Sz U4 Ub Wl k m q0 q2 u; lia | clear - Big C2 Cl Cs Ht Mu PKe Q2 Room2 Sz U4 Wl k m q0 q2 u; lia | lia])|]. split;[exact Ht|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. (clear; lia).
Qed.
Theorem met_four_word n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 Nat.even m=false -> leftCount m=2 -> 6<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\ t=S (S (3+2*(q+2))) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m true
   (sweep_size m+4*PK k+11+u*(PK k+3)+t) 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u Ev Two K7 Room Room2 Last Stop Ar U4 TD Start.
 destruct (met_four_dead n q rear Fb h a t g R src Ev Two K7 Room Room2 Last Stop Ar U4 TD Start)
   as (s & mm & CD & H). cbv zeta in H. fold m k u in H.
 destruct H as (mid & qq & Run & Sz & (Q64 & Qc) & Ht & Pa).
 destruct (rear_price k q s mm K7 Last (proj1 Room) Stop CD) as ((Bc & Lo & Hi) & Rs).
 cbv zeta in Bc,Lo,Hi,Rs.
 set (cr:=cycleRear k (firstIndex false (18+4*q)) (3+2*(q+2))
   (lowerGap k (firstIndex false (18+4*q)) (3+2*(q+2)) (bigToken s mm))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 set (b:=negb (Nat.even u)) in *.
 set (p:=2*PK k+3) in *.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP k)).
 { unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 set (Qe:=fun e:sst=>lin3i39_walk.entryR 9 (p4 (upperP (S m+2))) true (qq+p+(if b then 3 else 2)) 3 e).
 assert (St:forall s0,deadR 9 (p4 (upperP (S m+2))) b qq 3 s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (olderRuns k cr O) 0inf=ob (den O 0inf)).
 { intros s0 Me. change (S m+2) with k in Me.
   assert (Qc2:qq+p+1<=(4*P0K k+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. lia. }
   pose proof (pinch_size m) as Szz. change (S m+2) with k in Szz.
   assert (Q66:66<=qq) by (destruct b;(clear - Big Ht Last PKe Sz Szz U4 UPe k m u; lia)).
   pose proof (small_cost (P0K k) qq ltac:(clear - Big k;lia) ltac:(clear - Big PKe Qc2 k p;lia)) as V0.
   pose proof (small_cost (P0K k) (qq+p) ltac:(clear - Big k;lia) ltac:(clear - Qc2 k p;lia)) as V1.
   pose proof (small_cost (P0K k) (qq+p+1) ltac:(clear - Big k;lia) ltac:(clear - Qc2 k p;lia)) as V2.
   pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k;lia))) as Cp.
   pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k;lia))) as Cu.
   destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) b qq s0 (N.of_nat cr)
     ltac:(unfold rOK;(clear;lia)) ltac:(clear - Big PKe UPe k;lia) ltac:(fold p;(clear - Big PKe UPe k p;lia)) ltac:(clear - Q66;lia) ltac:(fold p;(clear - Big Cl Lim PKe Qc k p;lia))
     ltac:(fold p;(clear - B1 Cp Lz V0 k p;lia)) ltac:(fold p;(clear - B1 Cp Cu Lz k p;lia)) Bc ltac:(fold p;(clear - B1 Cp Cu Lo V1 cr k p;lia)) ltac:(fold p;(clear - B1 Cp Cu Hi Lo V2 cr k p;lia))
     ltac:(unfold deadR in Me;destruct b;exact Me)) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split.
   - unfold Qe,lin3i39_walk.entryR. change (S m+2) with k. exact Mf.
   - exact (older_item k cr O). }
 destruct (met_step _ m _ Qe _ (den O) mid St Pa) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|]. split;[exact Ht|].
 unfold lin3i44_pass.enteredM. unfold Qe in Md.
 replace (sweep_size m+4*PK k+11+u*(PK k+3)+t) with (qq+p+(if b then 3 else 2))
   by (unfold p;destruct b;(clear - Sz k m u; lia)).
 exact Md.
Qed.
End lin3v16_pinch4.

Module lin3v21_tight.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e708_lean
 lin3e708_shape lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_trail lin3v09_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tight_gaps k i n (G:N) : nth n (GsT k i n G) 0%N=G /\ skipn (S n) (GsT k i n G)=[].
Proof.
 unfold GsT. split.
 - rewrite app_nth2 by (rewrite length_map,length_seq;lia).
   rewrite length_map,length_seq,Nat.sub_diag. reflexivity.
 - apply skipn_all2. rewrite length_app,length_map,length_seq. cbn [length]. lia.
Qed.
Theorem one_tight k i n G m p ms :
 3<=k -> S m=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,Some p)::ms) ->
 let t:=tokJ k (i+2) (m+3) in
 (1<=m /\ P0K k<=p<PK k /\ broad k (Z.to_N t-2)%N /\ (14<t)%Z) /\
 leanT k i n m p G=OLean p (PK k-p-1) (Z.to_N t) (Z.to_N (Z.of_N G-4*((t-14)/3)-12)) [] /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T t. subst n.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & _ & H & U & B & Lo & Hi & _ & Next).
 assert (P:1<=p) by (unfold hK in H;destruct (Nat.odd k);lia).
 assert (A:(14<tokJ k (i+2) (m+3)<capK k)%Z).
 { split.
   - pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
   - eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;lia. }
 destruct (lean_token k (i+2) (m+3) K ltac:(lia) Y A) as (Price & W & _).
 pose proof (lean_floor _ _ _ _ P Price Hi) as Floor.
 split;[split;[exact M|split;[lia|split;[|exact (proj1 A)]]]|split;[|split;[unfold expOK in *;lia|auto]]].
 - unfold mark in W. rewrite Z2N.inj_sub in W by lia. exact W.
 - unfold leanT. cbv zeta. destruct (tight_gaps k i (S m) G) as (J & Z). rewrite J,Z. reflexivity.
Qed.
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> lin3e105_skel.rN (Z.to_N (Z.of_N g-4*x-12))=lin3e105_skel.rN g.
Proof.
 intro H. unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
Inductive seriesT k (g:N) n : nat -> nat -> list obL -> Prop :=
| baseT m p t : 1<=m -> m+1=n -> P0K k<=p<PK k -> broad k (t-2)%N ->
 seriesT k g n (m+1) 1 [OLean p (PK k-p-1) t g []]
| extendT t u tail m o : seriesT k g n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesT k g n (m+1) (S u) (o::tail).
Lemma seriesT_bound k g n t u os :
 seriesT k g n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
Lemma trail_extendT k g n ms :
 3<=k ->
 forall i t u os,
 seriesT k g n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesT k g n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendT _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem plan_seriesT k y b v i n G p :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1=n -> firstTag k y b v=Some p ->
 (firstRoom k y b v n \/ exactRoom k i n G) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n (b+1) (S v)
  (trlO k i n G [] (plan k y v)) /\ (14<tokJ k (i+2) (n+2))%Z.
Proof.
 intros K B A T Tg R Z E L C.
 pose proof (exact_ready k y b v i n G K B A ltac:(lia) R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A ltac:(lia)) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *. rewrite Tg in *.
 set (m:=firstCount k y b v) in *.
 cbn [length] in D. destruct Sp as (V & W).
 destruct (one_tight k i n G m p tl K ltac:(lia) E C Ok) as ((M & Pp & Bt & T14) & El & X & Yc & Rn).
 cbn [trlO]. rewrite El.
 replace (m+3) with (n+2) in * by lia.
 pose proof (baseT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n m p _ M T Pp Bt) as H.
 pose proof (trail_extendT k _ n tl K _ _ _ _ H W X Yc Rn) as Q.
 cbn [trlN] in Last. rewrite Last in Q. replace (1+length tl) with (S v) in Q by lia. exact (conj Q T14).
Qed.
End lin3v21_tight.

Module lin3v21_walk.
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem series_walkT r k G n t u os :
 rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+2+t=q+u*(PK k+3)+n /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros R0 K H. induction H as [m p tt M N Pp Bt | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (J:forall j h,j<>KV -> snugR r k j h q 2 s ->
     exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d).
   { intros j h Jv Fj. exact (lean_read_r r k p tt j h q s R0 K Jv Q ltac:(lia) Pp Bt Fj). }
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ phase_r r k f (q+PK k+1) d).
   { destruct f;cbn [phase_r] in *;apply J;[discriminate|exact F|discriminate|exact F]. }
   destruct X as (d & V & A).
   exists d,(q+PK k+1). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|].
   pose proof (proj1 (large_scale k K)) as U0.
   intro R. cbn [runsL trailRuns]. unfold leanRuns.
   rewrite trailRuns_den,trRuns_den,endRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesT_bound _ _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma rejoin_two r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> (BQ q<=X)%Z -> 2<=q ->
 margin r X KV h q 2 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R Y D Q F A B.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=2) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X0 & V & W).
 exists d. split;[exact X0|]. split.
 - eapply vmk_sk;[exact X0|exact F|]. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*X))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X))%Z.
   lin3xs6_rel.resc.
Qed.
End lin3v21_walk.

Module lin3v21_three.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Opaque trailIndex measured.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Definition leanHead n h t : Prop :=
 let m:=S n in let k:=level n in let v:=turnsLeft m h-1 in
 t<firstCount k (tailOffset m) (tailSeed m) v+2 /\ firstTag k (tailOffset m) (tailSeed m) v<>None.
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
End lin3v21_three.

Module lin3xt6_core.
(* Route-free.  The register's pass over a trail whose head is a lean unit (lin3v21_tight.seriesT), that unit's death end, and the frozen word behind it, for the registers of all routes at once.
   x = the head digit the register carries on KE / KV (its K1 carries 1-x): x = 1 on the pinch, the fold and the line, x = 0 on the child.
   StepB = both step relations in use (StepM of the metered routes, StepOKL of the child); phaseX r k 1 = lin3f10_stage.phase_r, phaseX r k 0 = lin3f11_walk.phaseM. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition StepB (s:sst) (obj:side->side) (len:nat) (e:sst) : Prop := StepM s obj len e /\ lin3f79_base.StepOKL s obj len e.
Lemma StepB_trans s o1 a1 s1 o2 a2 s2 : StepB s o1 a1 s1 -> StepB s1 o2 a2 s2 -> StepB s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof. intros [A B] [C D]. split;[exact (StepM_trans _ _ _ _ _ _ _ A C)|exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ B D)]. Qed.
Lemma trainB hs s s' : vtrain s hs=Some s' -> StepB s (lin3d25_train.trainR (List.map N.to_nat hs)) (lin3e107_cfold.tlenN hs) s'.
Proof. intro H. split;[exact (trainM_ok _ _ _ H)|exact (lin3f79_base.vtrainC_okL _ _ _ H)]. Qed.
Lemma wordB k o s d : lin3e93_sweep.vobj s (view k o)=Some d -> StepB s (wordSide k o) (lin3e107_cfold.olen [view k o]) d.
Proof. intro H. split;[exact (wordM_law _ _ _ _ H)|exact (lin3f79_base.word_lawL _ _ _ _ H)]. Qed.
Lemma endB s g d : lin3e93_sweep.vend s true g=Some d -> StepB s (lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] g]) (lin3e107_cfold.olen [lin3e51_sweepv.OA [] g]) d.
Proof. intro H. assert (E:lin3e93_sweep.vobj s (lin3e51_sweepv.OA [] g)=Some d) by exact H. split;[exact (fullM_motion _ _ _ _ E)|exact (lin3f79_base.full_motionL _ _ _ _ E)]. Qed.
Lemma itemB s it d : vitemV s it=Some d -> StepB s (itemV it) (lin3e136_foldv.ilenV1 it) d.
Proof. intro H. split;[exact (vitemVM_ok _ _ _ H)|exact (lin3f79_base.vitemVC_okL _ _ _ H)]. Qed.
Definition phaseX r k (x:nat) (f:bool) q := if f then snugR r k KE x q 2 else snugR r k K1 (1-x) q 2.
Definition gainX (x:nat) (f:bool) := match x with 0 => gainM f | _ => 2 end.
Definition offX (x:nat) (f:bool) u := match x with 0 => offM f u | _ => 1 end.
Lemma offX_step x f u : 1<=u -> offX x f (S u)+2=offX x (negb f) u+gainX x f.
Proof. intro U. destruct x;cbn [offX gainX];[exact (offM_step f u U)|reflexivity]. Qed.
Lemma offX_one x f : offX x f 1=1.
Proof. destruct x;reflexivity. Qed.
Lemma whole_readX r k t m o x f q s : x<=1 ->
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=lin3e707_train.ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phaseX r k x f q s ->
 exists a d,lin3e93_sweep.vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phaseX r k x (negb f) (q+PK k+(t-m)+gainX x f) d.
Proof.
 intros X R K Q C M D F. destruct x as [|[|x]];[| |exfalso;clear -X;lia].
 - assert (F1:phaseM r k f q s) by (destruct f;exact F).
   destruct (whole_readM r k t m o f q s R K Q C M D F1) as (a & d & E & V & A). exists a,d. split;[exact E|]. split;[exact V|]. destruct f;exact A.
 - assert (F1:phase_r r k f q s) by (destruct f;exact F).
   destruct (whole_read_r r k t m o f q s R K Q C M D F1) as (a & d & E & V & A). exists a,d. split;[exact E|]. split;[exact V|].
   cbn [gainX]. replace (q+PK k+(t-m)+2) with (q+PK k+2+(t-m)) by (clear;lia). destruct f;exact A.
Qed.
Theorem series_walkX r k G n t u os x : x<=1 ->
 rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offX x f u<=lin3e707_train.ceiling k+t ->
 phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepB s obj len d /\ phaseX r k x b w d /\
  w+3+t=q+u*(PK k+3)+n+offX x f u /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros X01 R0 K H. induction H as [m p tt M N Pp Bt | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. rewrite offX_one in *.
   assert (J:forall j h,j<>KV -> snugR r k j h q 2 s ->
     exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d).
   { intros j h Jv Fj. exact (lean_read_r r k p tt j h q s R0 K Jv Q ltac:(lia) Pp Bt Fj). }
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ phaseX r k x f (q+PK k+1) d).
   { destruct f;cbn [phaseX] in *;apply J;[discriminate|exact F|discriminate|exact F]. }
   destruct X as (d & V & A).
   exists d,(q+PK k+1). do 2 eexists. split;[exact (trainB _ _ _ V)|].
   split;[exact A|]. split;[lia|].
   pose proof (proj1 (large_scale k K)) as U0.
   intro R. cbn [runsL trailRuns]. unfold leanRuns.
   rewrite trailRuns_den,trRuns_den,endRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesT_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offX_step x f u U1) as OS.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;(clear;lia)|(clear;lia)]).
   assert (O1:offX x (negb f) u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),(negb f);lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;(clear - G3 N Q;lia)) ltac:(unfold q1;(clear - C N OS;lia)) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
(* The lean unit's dead end (the closing gap reduced to gl) and the frozen word: on whatever side the register arrives, it leaves in K1 with head digit
   1-x and the residue of the word. The exit size does not depend on x or on the side. *)
Theorem lean_word r k x f w0 t u n gl os cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e /\
  (forall R Rr,den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) -> den (runsL k os R) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) (Lr & Gl1) Gl2 Bc (Clo & Chi) D0.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;(clear - Xf;lia)|(clear;lia)]).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *.
 assert (Ob:x=0 -> offX x f u=if b then 2 else 1).
 { intro X0. pose proof (Xf X0) as Ef. unfold b,lastSide. rewrite Ef,X0. cbn [offX]. unfold offM. destruct (Nat.even u);reflexivity. }
 assert (O1:x=1 -> offX x f u=1) by (intros ->;reflexivity).
 assert (Lim:w1+p+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (Qc:w1+p+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (W66:4*PK k+42<=w1) by (clear -W0 Mu4 PKe Big W0l T8 N1;lia).
 assert (Bq:forall y,y<=w1+p+6 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:((clear - Big; lia)) ltac:((clear - B1 Clo Gl1 Hy Lr Qc X01 p; lia))). }
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe X01;lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (compare_p4 (PK k) (upperP k) ltac:(clear - Big PKe UPe X01;lia)) as Up.
 pose proof (Bq w1 ltac:(lia)) as V0. pose proof (Bq (2+w1) ltac:(clear - X01 p;lia)) as V1. pose proof (Bq (3+w1) ltac:(lia)) as V2.
 pose proof (Bq (2+w1+p) ltac:(lia)) as V3. pose proof (Bq (3+w1+p) ltac:(lia)) as V4.
 pose proof (Bq (2+w1+p+1) ltac:(lia)) as V5. pose proof (Bq (3+w1+p+1) ltac:(lia)) as V6. pose proof (Bq (3+w1-1+p) ltac:(clear - X01 p;lia)) as V7.
 assert (X0:(0<=p4 (PK k))%Z) by (clear - B1 B2 X01; lia). assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 pose proof (lin3f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 assert (Fin:exists d2 e q,lin3e93_sweep.vend d1 true gl=Some d2 /\ vitemV d2 (Bword (PK k) cr)=Some e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
   lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - specialize (Ob eq_refl). rewrite Ob in W0. destruct b;cbn [phaseX] in Ph;unfold snugR in Ph.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(clear - B1 B2 Up;lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) KE 0 w1 d1 gl KV 0 (3+w1) R1 ltac:((clear - B1 B2 Clo Up p; lia)) ltac:((clear - Big N1 PKe T8 U4 W0 W0l; lia)) ltac:(discriminate) P18 ltac:((clear - Lr V0; lia)) ltac:((clear - Gl1; lia)) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false (3+w1) d2 cr R1
         ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) ltac:((clear - Big N1 PKe T8 U4 W0 W0l; lia)) ltac:(fold p;(clear - Lim p; lia)) ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V2 p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up p; lia)) Bc ltac:(fold p;(clear - B1 B2 Chi Clo Up V7 p; lia)) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(clear - B1 B2 Up;lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) K1 1 w1 d1 gl KE 0 (3+w1) R1 ltac:(clear - B1 B2 Clo Up p;lia) ltac:(clear - Big N1 PKe T8 U4 W0 W0l;lia) ltac:(discriminate) P18 ltac:(clear - Lr V0;lia) ltac:(clear - Gl1;lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) true (3+w1) d2 cr R1
         ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) ltac:((clear - Big N1 PKe T8 U4 W0 W0l; lia)) ltac:(fold p;(clear - Lim p; lia)) ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V2 p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up p; lia)) Bc ltac:(fold p;(clear - B1 B2 Chi Clo Up V4 p; lia)) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
   - specialize (O1 eq_refl). rewrite O1 in W0. destruct b;cbn [phaseX] in Ph;unfold snugR in Ph.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(clear - B1 B2 Up;lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) KE 1 w1 d1 gl KV 1 (3+w1) R1 ltac:(clear - B1 B2 Clo Up p;lia) ltac:(clear - Big N1 PKe T8 U4 W0 W0l;lia) ltac:(discriminate) P9 ltac:(clear - Lr V0;lia) ltac:(clear - Gl1;lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false (3+w1) d2 cr
         R1 ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) ltac:((clear - Big N1 PKe T8 U4 W0 W0l; lia)) ltac:(fold p;(clear - Lim p; lia))
         ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V2 p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up V4 p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up V6 p; lia)) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) K1 0 w1 d1 gl KE 1 (2+w1) R1 ltac:(clear - B1 B2 Clo Up p;lia) ltac:(clear - Big N1 PKe T8 U4 W0 W0l;lia) ltac:(discriminate) P9 ltac:(clear - Lr V0;lia) ltac:(clear - Gl1;lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) true (2+w1) d2 cr
         R1 ltac:((clear - Big PKe UPe; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe; lia)) ltac:((clear - Big N1 PKe T8 U4 W0 W0l; lia)) ltac:(fold p;(clear - Lim p; lia))
         ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V1 p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up V3 p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up V5 p; lia)) M2) as (e & E & Mf).
       cbv zeta in Mf. fold p in Mf. exists d2,e. eexists. split;[exact E2|]. split;[exact E|]. split;[|exact Mf]. lia. }
 destruct Fin as (d2 & e & q & E2 & E & Q & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ E2) (itemB _ _ _ E))) as Run.
 exists q. do 2 eexists. exists e. split;[exact Run|]. split;[exact Q|]. split;[exact Mf|].
 intros R Rr HR. cbv beta. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
End lin3xt6_core.

Module lin3xm8_site.
(* From the pair's place to the trail for CrossTwo, with the exact room of the closing six-gap. lin3v09_site.roomGuard asks headFits for CrossTwo, and
   headFits fails for a lean head; so the site step has its own proof here. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition twoRoom n q :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in
 headFits n (S k) (S d) \/ exactRoom ka (i0K ka+(trailIndex ka (S k)-2)) (S d) (L6K ka).
Theorem tail_two_room n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 twoRoom n q -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 unfold twoRoom in Guard. cbv zeta in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 assert (Fits:forall g,(L6K ka<=g)%N -> headFits n (S k) (S d) \/ exactRoom ka i (S d) g).
 { intros g0 P0. destruct Guard as [G|G];[left;exact G|right]. fold a i in G. exact (lin3v09_site.room_more _ _ _ _ _ P0 G). }
 destruct (finish_cross_room n l (S k) a (S d) _ _ c A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price (Fits _ Pay) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S k),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
End lin3xm8_site.

Module lin3xp0_site.
(* from the pair's place to the trail for CrossThree with the room asked in CrossThree's own closing gap g = countM + 3 (the gap tailData delivers),
   instead of the six-gap of lin3v09_site.roomGuard. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition threeRoom n q :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 headFits n (S (S k)) (S d) \/
 exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (N.of_nat (lin3e220_choice.countM ka (j+2) (S (2+d))+3)).
Theorem tail_three_strip n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 threeRoom n q -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 unfold threeRoom in Guard. cbv zeta in Guard. fold ka k d j in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+2) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (returned_trail n (S (S k)) (S d) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 match type of Pay with (_ <= ?g0)%N => assert (Fits:headFits n (S (S k)) (S d) \/ exactRoom ka i (S d) g0)
   by (destruct Guard as [G|G];[left;exact G|right;fold a i in G;exact G]) end.
 destruct (finish_cross_room n l (S (S k)) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
End lin3xp0_site.

Module lin3xt6_lser.
(* The trail series of CrossThree for either origin. The exact room of the closing gap replaces the price of a full or slack head: the head is slack or
   full (seriesW) or a lean unit (seriesT). *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e92_crossz lin3e787_stop lin3f01_enter lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay lin3v21_tight.
Local Opaque trailIndex lin3e699_pin.measured.
Theorem series_threeL o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 lin3v09_head.exactRoom ka i t g -> (L6K ka<=g)%N ->
 ((seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) \/
   seriesT ka (lin3v21_three.leanGap ka i t g) t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 intros ka m k j d h t a u i L Room2 Test Ar Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. (clear - A4 L Og a ka; lia). }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 pose proof Test as (_ & ((_ & En) & _) & Bad).
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V0. unfold t. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact (conj A4 (conj X (conj Ex P2)))|exact V]].
 assert (N:2*h+4<=cntA m o) by (unfold h;(clear - Room2 k m; lia)).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u;lia)).
 pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z a ka m u; lia))) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U i ka m t;lia)|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H P2) as Ct.
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei Lg M a d i j ka m t;lia)).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { rewrite <-Ei in En.
   assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (2+t) ltac:(clear - t;lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K i (t+1) ltac:(clear - A4 a d t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei Lg M a d i j ka m t;lia))) as J1.
   apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - A4 a d t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Ex1 i t;lia)))).
   replace (S (t+1)) with (2+t) in J1 by lia. clear - A4 J1 P2 Y2 a i ka t;lia. }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Le) H Ex1 Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold lin3v21_three.leanGap. exact (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tg (or_intror Ar) H Ex1 Pay C).
 - left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_intror Tg) H Ex1 Pay C).
Qed.
Theorem facts_threeL o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 intros ka m k j d h t a u i L Room2 Test.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 pose proof Test as (_ & ((_ & En) & _) & Bad).
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+4) by (clear - A4 Ei a i j;lia). apply V0. unfold t. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[exact (conj A4 (conj X (conj Ex P2)))|exact V].
Qed.
End lin3xt6_lser.
