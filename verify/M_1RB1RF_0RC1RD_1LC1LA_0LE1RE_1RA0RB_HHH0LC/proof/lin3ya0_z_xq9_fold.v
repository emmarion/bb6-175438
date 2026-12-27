From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e232_to_e493_land e259_to_i38_budget e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site
 e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill
 e756_to_i22_rear e758_to_i03_fold e775_to_xu2_fall e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range
 f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i02_to_v14_face
 i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v16_to_xt6_lser v21_cthree_to_cthree w26_to_xt4_ohead xd9_to_xv3_route
 xp0_to_xt6_three.
From BusyCoq Require BB62 TM.
From L3 Require lin3v09_head.
From L3 Require lin3e108_l1s lin3e213_train lin3e134_tok lin3e456_mar lin3e705_end lin3e51_wakef lin3e221_loop.
Import lin3d25_train lin3e37_lean lin3e108_l1s lin3e213_pair lin3e222_pair lin3e223_cycle lin3e331_unit lin3e707_train lin3f10_guard lin3e213_train
 lin3e216_room lin3e123_tg lin3f14_child lin3f10_stage lin3e709_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3h96_series
 lin3h96_walk lin3i03_walk lin3i39_walk lin3e17_law lin3f14_gap lin3f12_gap lin3f13_dead lin3v09_site lin3v21_tight lin3v21_walk lin3e134_tok
 lin3e137_cnt lin3e223_token lin3e224_rear lin3e308_test lin3e92_inv lin3e83_law lin3e699_pin lin3e456_mar lin3e705_end lin3f01_site lin3f01_guard
 lin3i05_law lin3i08_pass lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef
 lin3f15_child lin3v04_pass lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e368_origin lin3e36_res lin3e35_kap lin3e93_sweep.
Import lin3e699_guard lin3e671_law lin3e220_choice lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e787_stop lin3f01_enter lin3e504_hist
 lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3e787_pair.pairSite lin3e787_shift.beforeShift trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Notation qeTLF := lin3xn0_fold.qeTLF.
(* A CrossThree stop on a fold with the leaning strip behind it: the walk of the strip (Trail), the exit of the stop (Exit) and its reading. *)
Module Trail.
From L3 Require lin3e705_end lin3e213_train lin3e93_sweep.
Import lin3e705_end lin3e331_unit lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3f10_stage lin3e709_stage
 lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3h96_walk lin3i03_meter
 lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e17_law lin3e93_sweep lin3f14_gap lin3f15_child lin3f12_gap lin3f13_dead lin3f01_site
 lin3e787_stop lin3v09_site lin3v21_tight lin3v21_walk.
From L3 Require lin3e51_wakef lin3e93_sweep.
Import lin3e787_stop lin3v21_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Theorem three_trailS_strip n q Fb g cr R Rr :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossThree -> lin3f01_trail.headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g -> lin3v21_three.leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (3*PK k+10+u*(PK k+3)+t) (lin3e105_skel.rN (cr-bneed p)) e /\
  den (rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf).
Proof.
 intros k m t h a u p gl Ev Lc Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc (Clo & Chi) HR d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (lin3xp0_three.three_series_strip n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N0).
 fold m k t h a u in Ser,T14,Sm,U1,A4,Xa,N0. fold gl in Ser.
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;(clear;lia)).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by lia.
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkT 8 k _ t _ u _ R8 K Ser false (PK k+7) d0 ltac:(clear - Big PKe k;lia) ltac:(clear - Big Cl Cs Mu PKe Room2 k m t u;lia) D1)
   as (d3 & w1 & obj & len & Step & Ph & I & Eq).
 set (b:=lastSide false u) in *.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z) by lia.
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:((clear; lia))) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;(first [clear - T14 a k t; lia | clear; lia | lia])).
   split;[(clear - B1 B2 Clo Pg T14 Up a k p t;lia)|]. rewrite gap_res by (clear - Pg a k t;lia). exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear - k;lia)).
 assert (Lim:w1+p+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Cs I Mu Mu4 N0 Room2 Sq U4 h k m t u; nia). }
 assert (Qc2:w1+p+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Cs I Lim Mu Mu4 N0 PKe Room2 Sq UPe h k m p t u; nia). }
 assert (Bq:forall x,x<=w1+p+6 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z).
 { intros x Hx. exact (small_cost (P0K k) x ltac:(clear - Big k;lia) ltac:(clear - B1 B2 Clo Hx Qc2 Up k p;lia)). }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k;lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq w1 ltac:(clear - p;lia)) as Va. pose proof (Bq (2+w1) ltac:(clear - p;lia)) as Vb. pose proof (Bq (3+w1) ltac:(lia)) as Vc.
 pose proof (Bq (2+w1+p) ltac:((clear - p; lia))) as Vd. pose proof (Bq (3+w1+p) ltac:(clear - p;lia)) as Ve.
 pose proof (Bq (2+w1+p+1) ltac:(lia)) as Vf. pose proof (Bq (3+w1+p+1) ltac:(clear - p;lia)) as Vg.
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Fin:exists d4 e,vend d3 true gl=Some d4 /\ vitemV d4 (Bword (PK k) cr)=Some e /\
   lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (w1+p+5) (lin3e105_skel.rN (cr-bneed p)) e).
 { destruct b;cbn [phase_r] in Ph.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:(clear;lia) X0 ltac:(clear - B1 B2 Up k;lia)
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe U4 h k m t u;lia))) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) KE 1 w1 d3 gl KV 1 (3+w1) ltac:(unfold lin3f10_guard.rOK;(clear; lia))
       ltac:((clear - B1 B2 Clo Up k p; lia)) ltac:((clear - Big I PKe U4 h k m t u; lia)) ltac:(discriminate) P9 ltac:((clear - B1 B2 Clo Lr Up Va gl k p; lia)) ltac:((clear - B1 B2 Cap Clo Gl1 Up gl k p; lia)) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false (3+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;(clear; lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:((clear - Big I PKe U1 U4 h k m t u; lia)) ltac:(fold p;(clear - Lim k p; lia))
       ltac:(fold p;(clear - B1 Cp Lz Vc k p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up k p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up Ve k p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up Vg k p; lia)) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (3+w1+p+2) by lia. exact Mf.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:(clear;lia) X0 ltac:(clear - B1 B2 Up k;lia)
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe U4 h k m t u;lia))) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) K1 0 w1 d3 gl KE 1 (2+w1) ltac:(unfold lin3f10_guard.rOK;(clear; lia))
       ltac:((clear - B1 B2 Clo Up k p; lia)) ltac:((clear - Big I PKe U4 h k m t u; lia)) ltac:(discriminate) P9 ltac:((clear - B1 B2 Clo Lr Up Va gl k p; lia)) ltac:((clear - B1 B2 Cap Clo Gl1 Up gl k p; lia)) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) true (2+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;(clear; lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:((clear - Big I PKe U4 h k m t u; lia)) ltac:(fold p;(clear - Lim k p; lia))
       ltac:(fold p;(clear - B1 Cp Lz Vb k p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up k p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up Vd k p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up Vf k p; lia)) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (2+w1+p+3) by lia. exact Mf. }
 destruct Fin as (d4 & e & E4 & E & Mf).
 assert (E4':vobj d3 (lin3e51_sweepv.OA [] gl)=Some d4) by exact E4.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E4') (vitemVM_ok _ _ _ E))) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (3*PK k+10+u*(PK k+3)+t) with (w1+p+5) by (unfold p;(clear - I k t u;lia)). exact Mf.
 - symmetry. cbv beta. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
End Trail.
Module Exit.
From L3 Require lin3e134_tok lin3e368_origin lin3e35_kap lin3e705_end lin3e93_sweep.
Import lin3e712_rest lin3e134_tok lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e224_rear lin3e308_test lin3e368_origin lin3e92_inv
 lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require lin3e705_end lin3e51_wakef lin3e93_sweep.
Import lin3e705_end lin3f01_site lin3f01_guard lin3e136_foldv lin3e731_render lin3e51_wakef lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Opaque previousGaps.
From L3 Require lin3e456_mar lin3e705_end lin3e51_wakef lin3e93_sweep.
Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law
 lin3i08_pass lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3f15_child
 lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
Theorem three_exit_fold_strip n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in
 k mod 4=3 -> 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree -> 
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) false (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u K4 K7 Last Stop Guard Lh Lr Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 unfold lin3xp0_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a (S d) g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S d) g R c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 set (Qe:=fun e:sst=>mergedR (p4 (upperP k)) false (3*PK k+10+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S d) g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. rewrite Ea. unfold Qe.
   pose proof (Trail.three_trailS_strip n q (Fb1R m) g _ R O Ev One Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in Res. fold p in T. rewrite Res in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End Exit.
Theorem three_reading_fold_strip n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_read.leanBandX n ->
 4<=lin3v08_fold.uT n -> qeTLF n+length gs+1<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeTLF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop (Gd & Lh & Lr) U4 Lim Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3xn0_fold.qeTLF,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (Exit.three_exit_fold_strip n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Gd Lh Lr
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 unfold lin3v04_pass.mergedR in At.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) At) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
