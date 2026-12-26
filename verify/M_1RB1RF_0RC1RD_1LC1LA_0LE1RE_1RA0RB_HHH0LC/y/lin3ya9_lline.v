From L3 Require lin3e35_kap lin3e36_res lin3e37_lean lin3e134_tok lin3e221_blocks lin3e224_class lin3e227_relay lin3e308_gate lin3e308_test lin3e368_origin lin3e395_band lin3e707_token lin3e709_walk lin3e787_stop lin3f27_link lin3h05_origin lin3h94_tail lin3h96_series lin3i03_meter lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x07_site lin3xs6_z_x07_four lin3xs6_z_x03_tape lin3xs6_rel lin3x07_short lin3xj2_pass lin3ya3_z_xs4_line lin3ya7_exit.
From L3 Require lin3xt6_route lin3xv3_route lin3xv3_cross lin3xu9_two lin3f01_enter lin3ya9_site lin3e36_resK.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e83_law lin3e221_loop lin3e137_cnt lin3h92_meter lin3h05_origin.
From L3 Require lin3ya9_lpass lin3ya9_ltrail lin3ya9_fread lin3xw6_chain lin3xw6_site lin3xv8_fstep lin3xv3_lwin lin3e17_val lin3e93_sweep lin3e92_inv lin3h94_fold lin3f10_guard lin3e714_reserve lin3v20_lfour lin3xe1_wire lin3e368_origin lin3xt6_core.
(* lin3ya9_lline: THE LINE'S STOP CROSSFOUR, LATE AND NESTED LATE, any nesting depth, any window of lin3xw6_chain.nestW of the line's token (lateL k), below 60/13.
   The site lin3ya9_ltrail.four_fallO at origin true, an ordinary trail one pair further, so the opening of lin3xt6_route.route_even true applies to it as it is; the reading lin3ya9_fread.fall_four at head digit 1.
   Front F1, size qeFour = S qeShort, the lean CrossFour pass (lin3x07_cross.pass_fourF).  line_late_passF, line_late (LinePass).  No test, no level cap, no number width. *)
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition lateL (k:nat) : Z := tokJ k (lin3e227_relay.nextEight (indexO true (lastTurnL k)+8)+6) (S (S (lin3e227_relay.twoExtra (S (S (countO true (lastTurnL k))))))+2).
Section Line.
Variables (n e0:nat) (es:list nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Local Notation h3 := (S (S (S kk))).
Local Notation tt := (S (S dd)).
Local Notation u3 := (lin3h94_tail.turnsLeftO true (S n) h3).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(266864896*measuredL ka QL)<13*2^pK ka)%Z.
Hypothesis Win : lin3xw6_chain.nestW ka e0 es (lateL ka).
Theorem line_late_passF : lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia).
 pose proof Lo as Lo6. rewrite <-(lin3ya9_lpass.line_six n K9 Irr FD) in Lo6.
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & _).
 set (df:=lin3xv3_lwin.dfOf ka (lateL ka)). set (mm:=length es).
 pose proof (lin3xw6_chain.chain_len ka (e0::es) (PK ka) (PK ka-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. fold mm in Cl.
 assert (Wa:lin3e92_inv.expOK (jj+6) (tt+2) -> exists b0 bs,lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)=b0::bs /\
   lin3xw6_chain.fallOK ka mm (lateL ka) b0 bs (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es))).
 { intro Ex. exact (lin3xw6_chain.nestW_fall ka (jj+6) (tt+2) e0 es K ltac:(clear;lia) Ex Win). }
 destruct (lin3ya9_ltrail.four_fallO true mm (lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)) (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es)) n FbN QL Rr c K (lin3ya9_lpass.line_prepared n K9 Irr FD) Test Lo6 ltac:(clear -Cl;lia))
  as (mid & cr & w & Run & RP & RN & Gs & At & Tu & Ser & A4 & X & N & Ex2).
 { intro Ex. destruct (Wa Ex) as (b0 & bs & Eb & Fo). rewrite Eb. exact (proj1 Fo). }
 { exact Bs. }
 destruct (Wa Ex2) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb).
 fold (lateL ka) in At. set (a:=lin3h94_tail.trailIndexO ka true h3) in *.
 pose proof (lin3h96_series.count_smallO true n) as Cs. pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 destruct (lin3h94_tail.turns_specO true (S n) (S h3) N) as (_ & L4).
 assert (Eu:u3=S (lin3h94_tail.turnsLeftO true (S n) (S h3))) by exact Tu.
 assert (Tb:2*tt+2*lin3h94_tail.turnsLeftO true (S n) (S h3)<=cntA (S n) true+2).
 { clear - L4 X A4 Room2. unfold a,lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e227_relay.twoExtra,pairsO,countO,lin3e368_origin.firstIndex in *. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as Big.
 assert (Ts:lin3h94_tail.tailSeedO true (S n)=2) by (unfold lin3h94_tail.tailSeedO;rewrite Ev,Lc;reflexivity).
 pose proof (lin3xt6_route.rt_open (lin3xt6_route.route_even true n Ev Lc) FbN (S h3) (a+2) tt (lin3e37_lean.L6K ka)) as Op. cbv zeta in Op.
 specialize (Op (lin3xv8_fstep.fallObjE ka (lateL ka) (lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)) (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es)) [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr)))
   (fun e=>lin3e714_reserve.margin 9 (lin3e93_sweep.p4 (lin3e223_place.upperP ka)) lin3e93_sweep.K1 0 (lin3v20_lfour.qeFour n) 3 e) Rr
   ltac:(clear -A4;lia) ltac:(unfold lin3e368_origin.firstIndex in *;clear -X;lia) N).
 unfold lin3xt6_route.route_even in Op. cbn [lin3xt6_route.rt_land lin3xt6_route.rt_x lin3xt6_route.rt_f lin3xt6_route.rt_w lin3xt6_route.rt_r] in Op.
 destruct (Op) with (src:=mid) as (dst & Run2 & Md).
 { intros d0 D0.
   destruct (lin3ya9_fread.fall_four mm 1 8 ka false (PK ka+7) tt (lin3h94_tail.tailSeedO true (S n)+1) u3 _ (lateL ka) b0 bs _ _ w cr Rr d0
     ltac:(clear;lia) ltac:(discriminate) ltac:(unfold lin3f10_guard.rOK;clear;lia) ltac:(unfold lin3f10_guard.rOK;clear;lia) K ltac:(rewrite Ts;clear;lia) Ser
     ltac:(rewrite Eu;clear -Tb Cs U4;lia) ltac:(clear -Tb Cs U4;lia) ltac:(assert (PKe:PK ka=2*P0K ka+2) by reflexivity;rewrite PKe;clear -Big;lia) FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs RP RN D0)
    as (qx & obj & len & e & St & Qx & Mg & Eqq).
   exists obj,len,e. split;[exact St|]. split.
   - replace (lin3v20_lfour.qeFour n) with qx;[exact Mg|]. rewrite Ts in Qx. unfold lin3v20_lfour.qeFour,lin3v20_lfour.fourH,lin3v20_lfour.fourT. clear -Qx. lia.
   - rewrite <-Eqq,<-EB. reflexivity. }
 { exact At. }
 exists dst,3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 unfold lin3xs6_z_x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Md). intros e He.
 cbn [lin3x03_tape.slack]. rewrite Nat.add_0_r. exact (proj2 (lin3xs6_rel.marginF_low 9 _ _ _ _ _ e ltac:(clear;lia)) He).
Qed.
Theorem line_late : lin3ya3_z_xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_late_passF|]. rewrite (lin3xe1_wire.size_four n K9 Irr). clear. lia. Qed.
End Line.
