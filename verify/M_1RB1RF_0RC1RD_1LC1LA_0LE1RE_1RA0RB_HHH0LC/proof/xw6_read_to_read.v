(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e123_to_e707_start e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e259_to_i38_budget e331_pack_to_pack e33_to_e115_p10
 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e708_to_e709_stage
 e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e78_to_e79_pop e79_to_e455_front
 e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range f02_to_zq_fold f11_to_f80_f12_child f14_to_v16_word
 f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i05_to_w59_pinchs v16_to_xt6_lser v20_to_xm9_room xe0_to_xw6b_land xu9_to_xw6_site xv3_to_ya5_walk.
From L3 Require lin3xv8_fwalk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw6_walk.
(* The register reading of a nested late object of any nesting depth m, with the size length bs + Lf + 1 = PK + m. Head digit 1. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard lin3f10_body
 lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep lin3e111_marg
 lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk
 lin3xv8_ftr lin3xv8_fstep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem series_walkME x r k n t u os T b0 bs Lf g R2 :
 rOK r -> 3<=k -> lin3xe0_trail.seriesL k n t u os -> 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+x ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2+x<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+2+t=q+u*(PK k+3)+n+1+x /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intros R0 K H L1 Lp1 Lb FB B0 Rs. induction H as [N|t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lin3xv8_fwalk.fallTrain T (b0::bs) Lf)=Some d /\ phase_r r k f (q+length bs+3+Lf) d).
   { destruct f;cbn [phase_r] in *;[apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf KE 1)|apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf K1 0)];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+length bs+3+Lf). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (lin3xv8_fwalk.fall_denE k T (b0::bs) Lf g R2 L1).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lin3xe0_walk.lateL_bound _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
End lin3xw6_walk.

Module lin3xw6_read.
(* The register reading of a nested late CrossFour trail of any nesting depth m, route-free, head digit 1 (pinch, fold, line), from any start phase_r 8 k f w0.  The nested head (lin3xw6_walk, size length bs + Lf + 1 = PK + m), its closing gap g, train A m+1 markers shorter
   (lin3xw6_site.shortTrainN, PK-1-m markers) with closing gap w, then the older word with gap cr.  The sizes cancel: the exit is K1, digit 0, residue 3,
   with the same size as the late and the lean CrossFour exit, for every m <= P0K. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e227_relay lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e221_blocks lin3e368_origin
 lin3e83_law lin3e35_kap lin3e224_class lin3e91_chain lin3f01_enter lin3e699_pin lin3e707_token lin3e699_guard lin3e20_zone lin3e223_place
 lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter
 lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold lin3e36_res lin3e108_l1s lin3e96_ind lin3e331_unit
 lin3e707_train lin3e707_cost lin3f10_guard lin3f10_stage lin3e709_walk lin3h96_walk lin3e93_sweep lin3e37_lean lin3e17_val lin3f14_child
 lin3e707_start lin3e111_marg lin3e216_room lin3e105_skel lin3e714_reserve lin3e0_fastphi lin3b1_jump lin3xe0_step lin3xe0_trail lin3xe0_site
 lin3xe0_walk lin3xe0_read.
Local Opaque trailIndex lin3f01_trail.headFits measured previousGaps.
Lemma shortN_den k n w O : den (lin3xw6_site.shortTrainN k n w O) 0inf=lin3e51_sweepv.objsV [lin3e51_sweepv.OA (dtsN (PK k-n)) (N.of_nat w)] (den O 0inf).
Proof. unfold lin3xw6_site.shortTrainN. rewrite lin3e20_den.trainRunsN_den. reflexivity. Qed.
Theorem nest_four_readM m k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 :
 6<=k -> 1<=sd<=8 -> lin3xe0_trail.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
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
 assert (R9:rOK (8+1)) by (unfold rOK;(clear; lia)).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear;lia. }
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (C:w0+u*(PK k+3)+nt+2+m<=lin3e707_train.ceiling k+sd) by (rewrite Cl;(clear - Big Mb Mu PKe Sd Tb W0h W0l;lia)).
 destruct (lin3xw6_walk.series_walkME m 8 k nt _ u os T b0 bs Lf g (lin3xw6_site.shortTrainN k (S m) w (olderRuns k cr Rr)) R8 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0
   ltac:(clear - W0l;lia) ltac:(clear - C;lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 assert (W1:w1+sd+1=w0+u*(PK k+3)+nt+m) by lia. clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k) by (rewrite Cl;lia).
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. clear - C2 Hx;lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. clear - Big PKe;lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;(clear - B1 B2; lia)).
 assert (Wn:(p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z) by lia.
 assert (Wr:rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia. }
 assert (Fin:exists e1 e,vend d1 true g=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-S m)) (N.of_nat w))=Some e /\
   margin 9 (p4 (upperP k)) KV 1 (w1+PK k+4-m) (rN (N.of_nat w)) e).
 { destruct b;cbn [phase_r] in Lv.
   - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 g KV 1 (3+w1) R8 ltac:((clear - AA B1 B2 Clo Whi Wlo Wm; lia)) ltac:((clear - Big PKe Sd U4 W0l W1; lia)) ltac:(discriminate) Lv
       ltac:(pose proof (Bm w1 ltac:((clear - Big PKe; lia)));(clear - Clo G1 H Y64; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (short_v 8 k 1 (PK k-S m) (3+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:((clear - Big PKe Sd U4 W0l W1; lia)) ltac:((clear - Big Clo Mb PKe Y64; lia)) ltac:((clear - Big Cl Mb Mu PKe Sd Tb W0h W0l W1; lia)) Y64
       (lift_ok 8 (upperP k) (3+w1+(PK k-S m-1)) R8 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Sd U4 W0l W1; lia)))
       ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-S m-1)) ltac:((clear - Big PKe; lia)));(clear - AA B1 B2 Clo H Wlo Wm Wn Y64; lia)) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m) with (3+w1+(PK k-S m)+2) by (clear - Big Clo Mb PKe Sd U4 W0h W0l W1 Y64;lia). exact M.
   - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 g KE 1 (2+w1) R8 ltac:((clear - AA B1 B2 Clo Whi Wlo Wm; lia)) ltac:((clear - Big PKe Sd U4 W0l W1; lia)) ltac:(discriminate) Lv
       ltac:(pose proof (Bm w1 ltac:((clear - Big PKe; lia)));(clear - Clo G1 H Y64; lia)) ltac:((clear - G2; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (short_e 8 k 1 (PK k-S m) (2+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:((clear - Big PKe Sd U4 W0l W1; lia)) ltac:((clear - Big Clo Mb PKe Y64; lia)) Y64
       (lift_ok 8 (upperP k) (2+w1+(PK k-S m)) R8 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Sd U4 W0l W1; lia)))
       ltac:(rewrite nat_N_Z;pose proof (Bm (2+w1+(PK k-S m)) ltac:((clear - Big PKe; lia)));(clear - AA B1 B2 Clo H Wlo Wm Wn Y64; lia)) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4-m) with (2+w1+(PK k-S m)+3) by (clear - Big Clo Mb PKe Sd U4 W0h W0l W1 Y64;lia). exact M. }
 destruct Fin as (e1 & e & V1 & V & M). rewrite Wr in M.
 set (qd:=w1+PK k+4-m) in *. set (p:=2*PK k+3) in *.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear;lia)).
 assert (Sq2:((4*(4*PK k+8)+16)*(4*(4*PK k+8)+16)=1024*(P0K k*P0K k)+1024*(5*P0K k)+64*100)%nat) by (rewrite PKe;clear;lia).
 assert (Lim:qd+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe,Sq2. unfold qd,p. clear -W1 Mu Tb Sq W0h Sd PKe. lia. }
 assert (Q66:66<=qd) by (unfold qd;(clear - Big PKe Sd U4 UPe W0l W1;lia)).
 assert (Bq:forall y,y<=qd+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[(clear - Big;lia)|]. assert (Hz:y<=lin3e707_train.ceiling k) by (rewrite Cl;unfold qd,p in Hy;clear -Hy W1 Mu Tb Sq W0h Sd PKe;lia). unfold lin3e707_train.ceiling in Hz. clear - Hz;lia. }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe Q66 qd;lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq qd ltac:(clear - p qd;lia)) as Q0. pose proof (Bq (qd+p) ltac:(lia)) as Q2. pose proof (Bq (qd+p+1) ltac:(clear - p qd;lia)) as Q3.
 destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false qd e (N.of_nat cr)
   R9 ltac:((clear - Big PKe Q66 UPe qd; lia)) ltac:(unfold p;(clear - Big PKe Q66 UPe qd; lia)) Q66 ltac:(fold p;(clear - Lim p qd; lia))
   ltac:(fold p;(clear - AA B1 B2 Clo Cp Lz Q0 Q66 Whi Wlo Wm p qd; lia)) ltac:(fold p;(clear - Cu Lz Q66 Y64 p qd; lia)) Bc ltac:(fold p;(clear - AA B1 B2 Clo Q2 Q66 Whi Wlo Wm p qd; lia)) ltac:(fold p;(clear - AA B1 B2 Chi Clo Q3 Q66 Whi Wlo Wm p qd; lia)) M) as (e2 & Ew & M2).
 cbv zeta in M2. fold p in M2. rewrite RN in M2.
 assert (V0:vobj d1 (lin3e51_sweepv.OA [] g)=Some e1) by exact V1.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V0)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V) (lin3i03_meter.vitemVM_ok _ _ _ Ew)))) as Run.
 do 2 eexists. exists e2,(qd+p+2).
 split;[exact Run|]. split;[unfold qd,p;(clear - Q66 W1 qd;lia)|]. split;[exact M2|].
 rewrite Eq,shortN_den,lin3f15_child.older_item. reflexivity.
Qed.
End lin3xw6_read.
