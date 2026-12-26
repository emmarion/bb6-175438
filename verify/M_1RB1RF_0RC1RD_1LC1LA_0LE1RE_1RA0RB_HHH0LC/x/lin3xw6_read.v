From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e227_relay lin3e35_kap lin3e368_origin lin3e395_band lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e787_stop lin3e83_law lin3e91_chain lin3f01_enter lin3f01_guard lin3f01_site lin3f02_child lin3f27_link lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_gap lin3h97_link lin3i03_fold lin3i03_front lin3i03_lead lin3i03_meter lin3i08_root lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e712_rest lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e224_class lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_child lin3e707_token lin3e714_train lin3e715_saved lin3e699_guard lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
From L3 Require lin3e92_inv lin3h96_series lin3w24_room lin3e36_res lin3e79_pop lin3e451_pairs lin3e330_five lin3e760_fold lin3e332_append lin3h94_lead lin3e758_meter lin3e51_sweepv lin3e20_den lin3e707_train lin3e707_cost lin3f14_child lin3xe0_num lin3h96_gap lin3i16_three.
From L3 Require Import lin3e36_res lin3e108_l1s lin3e96_ind lin3e331_unit lin3e707_train lin3e707_cost lin3f10_guard lin3f10_stage lin3e709_walk lin3h96_walk lin3e93_sweep lin3e37_lean lin3e17_val lin3f14_child lin3e707_start lin3e111_marg.
From L3 Require Import lin3e216_room lin3e105_skel lin3e714_reserve lin3e0_fastphi lin3b1_jump lin3xe0_step lin3xe0_trail lin3xe0_site lin3xe0_walk lin3xe0_read.
From L3 Require lin3e17_law lin3e213_train lin3xv3_lwalk lin3xv3_lstep lin3xw6_walk lin3xv8_fstep lin3xw6_site lin3e20_den lin3v16_word lin3f15_child lin3xv3_num lin3e216_room lin3e126_foldz.
Local Open Scope nat_scope.
(* lin3xw6_read: THE REGISTER READING OF A NESTED LATE CROSSFOUR TRAIL OF ANY NESTING DEPTH m, ROUTE-FREE, head digit 1 (pinch, fold, line), from any start phase_r 8 k f w0
   (lin3xv8_fread.nest_four_read with m a variable).  The nested head (lin3xw6_walk, size length bs + Lf + 1 = PK + m), its closing gap g, train A m+1 markers shorter
   (lin3xw6_site.shortTrainN, PK-1-m markers) with closing gap w, then the older word with gap cr.  The sizes cancel: the exit is K1, digit 0, residue 3,
   with the SAME size as the late and the lean CrossFour exit, for every m <= P0K.  Mentions the old base: margin, rOK. *)
Lemma shortN_den k n w O : den (lin3xw6_site.shortTrainN k n w O) 0inf=lin3e51_sweepv.objsV [lin3e51_sweepv.OA (dtsN (PK k-n)) (N.of_nat w)] (den O 0inf).
Proof. unfold lin3xw6_site.shortTrainN. rewrite lin3e20_den.trainRunsN_den. reflexivity. Qed.
Theorem nest_four_readM m k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 :
 7<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w -> lin3f15_child.rearPrice k cr -> rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))=3 ->
 phase_r 8 k f w0 d0 ->
 exists obj len e q,StepM d0 obj len e /\ q+sd=w0+u*(PK k+3)+nt+3*PK k+8 /\
  margin 9 (p4 (upperP k)) K1 0 q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w (olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf).
Proof.
 intros K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb (G1 & G2) Gr ((Wlo & Whi) & Wm) (Bc & Clo & Chi) RN D1.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (C:w0+u*(PK k+3)+nt+2+m<=lin3e707_train.ceiling k+sd) by (rewrite Cl;lia).
 destruct (lin3xw6_walk.series_walkME m 8 k nt _ u os T b0 bs Lf g (lin3xw6_site.shortTrainN k (S m) w (olderRuns k cr Rr)) R8 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 assert (W1:w1+sd+1=w0+u*(PK k+3)+nt+m) by lia. clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k) by (rewrite Cl;lia).
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 assert (Wn:(p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z) by lia.
 assert (Wr:rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia. }
 assert (Fin:exists e1 e,vend d1 true g=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\
   margin 9 (p4 (upperP k)) KV 1 (w1+PK k+4-m) (rN (N.of_nat w)) e).
 { destruct b;cbn [phase_r] in Lv.
   - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 g KV 1 (3+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv
       ltac:(pose proof (Bm w1 ltac:(lia));lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (dead_shortV 8 k (PK k-S m) (3+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:(lia) ltac:(lia) ltac:(lia) Y64
       (lift_ok 8 (upperP k) (3+w1+(PK k-S m-1)) R8 ltac:(unfold upperP,Pnx;lia))
       ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-S m-1)) ltac:(lia));lia) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m) with (3+w1+(PK k-S m)+2) by lia. exact M.
   - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 g KE 1 (2+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv
       ltac:(pose proof (Bm w1 ltac:(lia));lia) ltac:(lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (dead_shortE 8 k (PK k-S m) (2+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:(lia) ltac:(lia) Y64
       (lift_ok 8 (upperP k) (2+w1+(PK k-S m)) R8 ltac:(unfold upperP,Pnx;lia))
       ltac:(rewrite nat_N_Z;pose proof (Bm (2+w1+(PK k-S m)) ltac:(lia));lia) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m) with (2+w1+(PK k-S m)+3) by lia. exact M. }
 destruct Fin as (e1 & e & V1 & V & M). rewrite Wr in M.
 set (qd:=w1+PK k+4-m) in *. set (p:=2*PK k+3) in *.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Sq2:((4*(4*PK k+8)+16)*(4*(4*PK k+8)+16)=1024*(P0K k*P0K k)+1024*(5*P0K k)+64*100)%nat) by (rewrite PKe;ring).
 assert (Lim:qd+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe,Sq2. unfold qd,p. clear -W1 Mu Tb Sq W0h Sd PKe. lia. }
 assert (Q66:66<=qd) by (unfold qd;lia).
 assert (Bq:forall y,y<=qd+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. assert (Hz:y<=lin3e707_train.ceiling k) by (rewrite Cl;unfold qd,p in Hy;clear -Hy W1 Mu Tb Sq W0h Sd PKe;lia). unfold lin3e707_train.ceiling in Hz. lia. }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq qd ltac:(lia)) as Q0. pose proof (Bq (qd+p) ltac:(lia)) as Q2. pose proof (Bq (qd+p+1) ltac:(lia)) as Q3.
 destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false qd e (N.of_nat cr)
   R9 ltac:(lia) ltac:(unfold p;lia) Q66 ltac:(fold p;lia)
   ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M) as (e2 & Ew & M2).
 cbv zeta in M2. fold p in M2. rewrite RN in M2.
 assert (V0:vobj d1 (lin3e51_sweepv.OA [] g)=Some e1) by exact V1.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V0)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V) (lin3i03_meter.vitemVM_ok _ _ _ Ew)))) as Run.
 do 2 eexists. exists e2,(qd+p+2).
 split;[exact Run|]. split;[unfold qd,p;lia|]. split;[exact M2|].
 rewrite Eq,shortN_den,lin3f15_child.older_item. reflexivity.
Qed.
