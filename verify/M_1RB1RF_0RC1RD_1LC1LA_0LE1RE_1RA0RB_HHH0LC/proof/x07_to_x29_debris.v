(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e221_partial e227_to_e335_child e232_to_e493_land e239_to_e506_start
 e246_to_h10_exit e259_to_i38_budget e26_to_e485_digits e308_factor_to_test e395_to_e761_measure e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e499_to_e512_hit e51_to_e93_frz e648_to_x93_return e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e702_to_xs8_enter
 e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e83_to_e89_tokj e84_to_e714_step e89_to_e701_range ex6u_to_xb1_scan
 f14_to_v16_word f17_to_h93_rows h92_to_x75_band h94_to_x28_fser i03_to_v13_slot i03_to_zf0_contact i47_to_v14_pinchs v04_band_to_bsite
 x07_to_x28_ftrail x11_to_xx1_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x07_four.
Import List lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3b2_rle lin3e35_kap lin3e221_loop lin3e223_place lin3e227_relay lin3h05_origin
 lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Section Four.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Definition qeLift : nat := PK ka+4+u4*(PK ka+3)+S (S dd).
Lemma turns_four : ka mod 4=1 -> 9<=ka -> 4<=u4.
Proof.
 intros Irr K9.
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & Room2 & _).
 destruct (lin3v20_room.line_room n Irr K9) as (R1 & _). cbv zeta in R1.
 destruct (lin3v20_room.left_irr n Irr) as (Ev & _).
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*QL) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];clear;lia).
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - Room2;lia)) as (_ & E). rewrite Lc in E.
 clear - E R1 Cn Ek. lia.
Qed.
End Four.
End lin3x07_four.

Module lin3x29_debris.
Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e41_tow lin3e51_sweepv lin3e111_int lin3e111_marg lin3e123_tg
 lin3e223_place lin3e525_tick lin3e707_train lin3e714_reserve lin3e716_iter lin3e727_six lin3e105_skel lin3f10_guard lin3f23_read lin3e707_cost
 lin3f27_link lin3f27_fold lin3e714_step lin3h97_link lin3e93_sweep lin3e714_train lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape
 lin3v11_tierows lin3v13_slot lin3v13_scan lin3x11_debris lin3x11_rowm.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Transparent rearAfter savedCount.
Definition leanRear P (A Y:N) (T:list run) : list run :=
 trailRuns [lin3e525_tick.sixGap P;A;lin3e525_tick.sixGap (P-1)] (runsA (P-1) (Some Y) T).
Definition leanOK P (A Y:N) : Prop :=
 lin3e105_skel.rN A=3 /\ (Z.of_N A<=64*p4 (Pnx P))%Z /\ (p4 P<=Z.of_N Y<=64*p4 (Pnx P))%Z.
Lemma six_low P : 128<=P -> (p4 P<=Z.of_N (lin3e525_tick.sixGap P)<=64*p4 P)%Z.
Proof.
 intro L. unfold lin3e525_tick.sixGap. split;[|exact (proj2 (lin3e707_train.six_bound P P (le_n _)))].
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. pose proof (big_price P L). lia.
Qed.
Lemma six_pred P : 128<=P -> (p4 P<=Z.of_N (lin3e525_tick.sixGap (P-1)))%Z.
Proof.
 intro L. unfold lin3e525_tick.sixGap. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L (P-1)) as E. rewrite <-p4_eq in E. replace (S (P-1)) with P in E by lia. pose proof (big_price P L). lia.
Qed.
Theorem bottom_lean mg P (fr:front) A Y q s :
 rOK mg -> rOK (mg+1) -> 129<=P -> leanOK P A Y -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 (fr=FE /\ stateG mg P (FE,3) q s \/ fr=FV /\ stateG mg P (FV,3) (S q) s) ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) (q+P+5) e /\
  forall T,den (leanRear P A Y T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L (Ar & Ab & Yb) Q Lim H. set (C:=Pnx P) in *.
 assert (I:129<=C) by (unfold C,Pnx;lia).
 pose proof (big_price C ltac:(lia)) as X1.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply p4_mono;unfold C,Pnx;lia).
 assert (Cost:forall j,j<=P+3 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 pose proof (Cost 0 ltac:(lia)) as S0. rewrite Nat.add_0_r in S0. pose proof (Cost 1 ltac:(lia)) as S1. pose proof (Cost 2 ltac:(clear - L;lia)) as S2.
 pose proof (Cost (P+2) ltac:(lia)) as S3. clear Cost. rewrite Nat.add_1_r in S1. replace (q+2) with (S (S q)) in S2 by lia.
 pose proof (six_low P ltac:(lia)) as G.
 assert (Mk:exists a,vmk s (lin3e525_tick.sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [[_ H]|[_ H]];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (bank_marker (mg+1) (p4 C) KE 1 q 3 s (lin3e525_tick.sixGap P) R ltac:(clear - C Mono S0;lia) X1 ltac:(clear - C I Q;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - G S0;lia)) ltac:(clear - C G Mono;lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (rejoin_any (mg+1) (p4 C) 1 (S q) s (lin3e525_tick.sixGap P) R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E1 & H1).
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S q) 2 a A R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];apply N2Z.is_nonneg) Ab) as (b & E2 & H2).
 rewrite Ar in H2.
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S (S q)) 3 b (lin3e525_tick.sixGap (P-1)) R ltac:(clear - C Mono S2;lia) X1 ltac:(clear - C I Q;lia) ltac:(discriminate) H2
   ltac:(cbn [mkGc];pose proof (six_pred P ltac:(clear - L;lia));(clear - H0 S2;lia))
   ltac:(pose proof (proj2 (six_low (P-1) ltac:(clear - L;lia)));pose proof (p4_mono (P-1) P ltac:(clear - L;lia));(clear - C H0 H3 Mono;lia))) as (c & E3 & H3).
 unfold lin3e525_tick.sixGap in H3. rewrite lin3e111_int.six_res in H3.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 destruct (scale_six (mg+1) C KE 1 (P-1) R ltac:(clear - C I;lia) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - L;lia)) (S (S (S q))) c ltac:(clear - C I Q;lia) ltac:(clear - C L L1 Lim;lia) H3) as (d & E4 & H4).
 replace (S (S (S q))+(P-1)) with (q+(P+2)) in H4 by lia.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) d Y KV 1 (3+(q+(P+2)))
   ltac:(clear - R;lia) ltac:(clear - C Mono S3;lia) ltac:(clear - C X1;lia) ltac:(clear - C I L Q;lia) ltac:(discriminate) H4 ltac:(clear - C S3 Yb;lia) ltac:(clear - C Yb;lia) eq_refl) as (e & O & F).
 assert (O':vobj s (OA ([lin3e525_tick.sixGap P;A;lin3e525_tick.sixGap (P-1)]++dtsN (P-1)) Y)=Some e).
 { cbn [vobj app vtrain]. rewrite E1,E2,E3,E4. exact O. }
 do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ O')|]. split.
 - unfold stateG. cbn [fst snd fK sH]. replace (q+P+5) with (3+(q+(P+2))) by lia. exact F.
 - intro T. exact (view_unit _ (P-1) Y T ltac:(lia)).
Qed.
Lemma row_restL mg d r u h a A Y fr qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 129<=P -> lin3h97_row.rowOK d r u -> guardsV d r u h (S a) -> fr<>FV -> leanOK P A Y ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=qa -> qa+S a*(P+3)+h+3*P+12<=limit P ->
 stateG mg P (fr,3) qa s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) q' e /\
  qa<=q'+1 /\ q'<=qa+S a*(P+3)+h+3*P+9 /\ qa+S a*(P+3)<=q'+1+savedCount d r u h (S a) /\
  forall T,den (rearAfter d r u h (S a) (leanRear P A Y T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nf Dg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedV_le d r u h (S a) Gd) as Sv.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P qa 3 s).
 { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
   ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz.
 assert (Bot:exists o l e,StepM e2 o l e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) (y+P+5) e /\
   forall T,den (leanRear P A Y T) 0inf=o (den T 0inf)).
 { destruct ((match a with 0=>negb fb | S _=>true end) && tightAt d r u h)%bool;cbn [endF] in M2.
   - exact (bottom_lean mg P FV A Y y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_intror (conj eq_refl M2))).
   - exact (bottom_lean mg P FE A Y y e2 R0 R0' L Dg ltac:(lia) ltac:(lia) (or_introl (conj eq_refl M2))). }
 destruct Bot as (o & l & e & Run & M & D).
 do 3 eexists. exists (y+P+5).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_afterL mg d r u h m A Y fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardM mg d r u h m (fr,3) lo hi -> 129<=P -> leanOK P A Y -> u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (FV,lin3e105_skel.rN Y) q' e /\
  q<=q'+1 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (leanRear P A Y T)) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G Big Dg Um Hh Q Nf H. unfold rowGuardM,rowGrow in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in *.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & _ & _ & _ & Lo & Hi).
 destruct (row_restL mg d r u h a A Y fr (q+c) s R0 R0' Big (Ok ltac:(clear;lia)) Gd Nf Dg
   ltac:(fold P;(clear - Es Lo P Q Um;lia)) ltac:(fold P;(clear - Hh Hi P Q Um;lia)) H)
   as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 exists o2,l2,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
End lin3x29_debris.
