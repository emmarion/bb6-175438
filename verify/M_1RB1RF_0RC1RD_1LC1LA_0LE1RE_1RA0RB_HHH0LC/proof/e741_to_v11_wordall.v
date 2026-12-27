(* 8 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_z09_fold c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e123_to_e707_start e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e138_to_e758_atom e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e259_to_i38_budget e26_to_e485_digits e331_pack_to_pack e343_to_e695_law e395_to_e761_measure e426_to_f44_endv e448_to_f23_slots e476_to_e683_wake
 e477_to_f03_head e491_to_e706_join e51_to_e111_item e51_to_e93_frz e601_to_zh2_arm e683_to_e758_ice e687_to_x04_spent e708_to_e709_stage
 e708_to_x04_series e714_to_x04_gap e74_to_e196_spill e758_to_i03_fold e82_to_e456_cap e84_to_e714_step e84_to_zq_form e93_to_e612_life
 e98_to_e130_ind h94_to_x28_fser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e741_train.
Import lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e105_skel lin3e107_sweep lin3e111_int lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_step
 lin3e714_train lin3e740_train lin3e740_end lin3e734_hold lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
Definition bareEnd q p := q+p+4.
Definition lastTrain P p := OT (dtsN (S p)) (N.of_nat (finishPay P)).
End lin3e741_train.

Module lin3e741_wake.
Import lin3r_rules lin3b2_rle lin3e35_hcr lin3e96_ind lin3e105_skel lin3e111_marg lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_train
 lin3e727_six lin3e740_train lin3e471_wake lin3e471_margin lin3e93_frz lin3e626_kind lin3e93_sweep.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma wake_space P q p :
 trainRoom P q p -> (BQ q<=frzroom KE (S p)<=16*p4 P)%Z.
Proof.
 intros (L & D & Q & U).
 unfold frzroom. cbn [isV]. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
 pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L).
 assert (M:(p4 (S (S p))<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 rewrite !p4S' in M. lia.
Qed.
End lin3e741_wake.

Module lin3i03_meter.
Import lin3r_rules lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e51_sweepv lin3e608_fold lin3e758_law lin3e758_meter lin3e714_unit lin3e136_foldv
 lin3e93_sweep lin3e760_motion lin3e709_stage lin3e709_render lin3e758_cash lin3e758_cost lin3e107_cfold lin3e96_ind.
Local Opaque p4 lin3e683_rank.rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV.
Definition StepM (s:sst) (obj:side->side) (len:nat) (e:sst) : Prop :=
 StepOKC s obj len e /\ (valid s -> expense s len e).
Lemma StepM_trans s o1 a1 s1 o2 a2 s2 :
 StepM s o1 a1 s1 -> StepM s1 o2 a2 s2 -> StepM s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof.
 intros [A C] [B D]. split;[exact (StepOKC_trans _ _ _ _ _ _ _ A B)|].
 intro Vs. exact (plus_cost _ _ _ _ _ (C Vs) (D (stay_valid _ _ _ _ Vs A))).
Qed.
Lemma trainM_ok hs s s' : vtrain s hs=Some s' -> StepM s (lin3d25_train.trainR (List.map N.to_nat hs)) (tlenN hs) s'.
Proof. intro H. split;[exact (vtrainC_ok _ _ _ H)|]. intro Vs. exact (train_cost _ _ _ Vs H). Qed.
Lemma fullM_motion s gs y d : vobj s (OA gs y)=Some d -> StepM s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro H. split;[exact (full_motion _ _ _ _ H)|]. intro Vs. exact (full_cost _ _ _ _ Vs H). Qed.
Lemma wordM_law k o s d : vobj s (view k o)=Some d -> StepM s (wordSide k o) (olen [view k o]) d.
Proof. intro H. split;[exact (word_law _ _ _ _ H)|]. intro Vs. exact (full_cost _ _ _ _ Vs H). Qed.
Lemma vobjXM_ok s o s' : vobjX s o=Some s' -> StepM s (fun r=>objsV [o] r) (olen1 o) s'.
Proof.
 intro H. split;[exact (vobjXC_ok _ _ _ H)|]. intro Vs.
 replace (olen1 o) with (olen [o]) by (cbn [olen];lia).
 rewrite <-olenZ_O,<-ilenW_O,<-ilenV_W.
 apply sweep_cost;[exact Vs|]. apply vsweepV_W,vsweepZ_W,vsweepX_Z.
 cbn [vsweepX]. rewrite H. reflexivity.
Qed.
Lemma vitemVM_ok s it s' : vitemV s it=Some s' -> StepM s (itemV it) (ilenV1 it) s'.
Proof. intro H. split;[exact (vitemVC_ok _ _ _ H)|]. intro Vs. exact (item_cost _ _ _ Vs H). Qed.
Lemma sweepM_lawCV its s s' : vsweepV s its=Some s' -> StepM s (itemsV its) (ilenV its) s'.
Proof. intro H. split;[exact (sweep_lawCV _ _ _ H)|]. intro Vs. exact (sweep_cost _ _ _ Vs H). Qed.
Definition metAt (M:Z) (n:nat) (P:sst->Prop) (obj:side->side) (c:Q*tape) : Prop :=
 exists s W G t, P s /\ Rep s W G /\ c=counted n s W G t obj /\ meter M s W G t.
Lemma met_weaken M n (P Q:sst->Prop) obj c : (forall s,P s -> Q s) -> metAt M n P obj c -> metAt M n Q obj c.
Proof. intros H (s & W & G & t & A & B). exists s,W,G,t. exact (conj (H s A) B). Qed.
Theorem met_step M n (P Q:sst->Prop) (obj obj2:side->side) c :
 (forall s,P s -> exists o len e,StepM s o len e /\ Q e /\ obj 0inf=o (obj2 0inf)) ->
 metAt M n P obj c -> exists dst,c -[tm]->* dst /\ metAt M n Q obj2 dst.
Proof.
 intros H (s & W & G & t & A & Rp & -> & Mt).
 destruct (H s A) as (o & len & e & [Run Cost] & Qe & E).
 destruct (Run W G Rp (Lpin n) t (obj2 0inf)) as (W' & G' & t' & Rp' & X & Eq).
 unfold counted. rewrite E. eexists. split;[exact X|].
 exists e,W',G',t'. split;[exact Qe|]. split;[exact Rp'|]. split;[reflexivity|].
 exact (meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ G Rp))) Eq).
Qed.
End lin3i03_meter.

Module lin3i03_lead.
Import lin3r_rules lin3e221_loop lin3e96_ind lin3e707_train lin3e707_start lin3e35_kap lin3e130_ind lin3e108_l1s lin3e478_moves lin3e332_append
 lin3e331_unit lin3b2_rle lin3e93_sweep lin3h94_tail lin3h94_fold lin3h94_lead lin3e760_fold lin3e758_meter lin3i03_meter.
Local Opaque lin3e606_gate.LevelInv lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt
 lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
Definition frontP m Fb (d:sst) : Prop := vtrain (sEA m Fb) (front m)=Some d /\ snug (S m+2) K1 0 (PK (S m+2)+7) 2 d.
Definition frontM (M:Z) m Fb (rear:list run) (dst:Q*tape) : Prop := metAt M m (frontP m Fb) (den rear) dst.
Theorem met_pass_frontO o n Fb h a t g R src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 metFold m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E L F.
 assert (J:finalPlanO o n h<>[]).
 { unfold finalPlanO. intro C. apply (f_equal (@length _)) in C.
   rewrite plan_length in C. discriminate. }
 rewrite (reset_G k g _ J) in F.
 unfold tailSeedO in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lead_passO o m Fb E L) as (d & P & D).
 destruct (trainM_ok _ _ _ P) as [H Cost].
 destruct (H _ _ A (Lpin m) u0 (den (rearRunsO o n h a t g R) 0inf))
    as (W' & G' & u & V & Y & Eq).
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|].
 exists d,W',G',u. split;[exact (conj P D)|]. split;[exact V|]. split;[reflexivity|].
 exact (meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ _ A))) Eq).
Qed.
End lin3i03_lead.

Module lin3i03_walk.
Import lin3e35_kap lin3e108_l1s lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage lin3b2_rle lin3e9_inv lin3f10_stage lin3f10_cycle
 lin3e709_walk lin3e709_render lin3e707_train lin3e707_token lin3f10_guard lin3f11_walk lin3i03_meter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem series_walkR r k G n t u os :
 rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepM s obj len d /\ leaving_r r k b w d /\ q+u*(PK k+3)<=w+1 /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ pending o=xs++[G]) /\
  w+length xs+1+t=q+u*(PK k+3)+n+(if b then 1 else 0) /\
  (forall R,den (runsL k os R) 0inf=obj (trailR (xs++[G]) (den R 0inf))).
Proof.
 intros R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   destruct (word_read_r r k G n m o f q s R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   exists a,(q+length (core k o)+tip f),xs,(wordSide k o),(olen [view k o]).
   split;[exact (wordM_law _ _ _ _ E)|].
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[unfold tip;destruct f;lia|].
   split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + unfold tip. destruct f;lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
End lin3i03_walk.

Module lin3i44_wake.
Import lin3r_rules lin3b2_rle lin3e96_ind lin3e105_skel lin3e107_cfold lin3e111_marg lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_train
 lin3e727_six lin3e740_train lin3e471_wake lin3e471_margin lin3e93_frz lin3e626_kind lin3e98_frz0 lin3e741_wake lin3e757_bound lin3e93_sweep.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Definition measuredRearR (r:Z) e m P q b R c :=
 exists s W G a,funding r false P q b s /\ Rep s W G /\
 c=counted m s W G a (den R) /\ (Z.of_nat (span s W G a)<=p4 (e-5))%Z.
Definition paidAwakeR (r:Z) e m P q p c :=
 exists s W G t, margin r (p4 P) KE 0 (S q) 4 s /\ Rep s W G /\
 c=counted m s W G t (fbehind (S p) 0) /\
 (Z.of_nat (span s W G t + List.length (fbL (S p) 0)) <=
  p4 (e-5)+Z.of_nat (List.length (fzBL (S p) (Nfz (S p)))))%Z.
Theorem measure_wakeR r e m P q p b R c :
 (1<=r)%Z -> trainRoom P q p -> suffix PlainB p=den R 0inf -> measuredRearR r e m P q b R c ->
 exists dst,c -[tm]->* dst /\ paidAwakeR r e m P q p dst.
Proof.
 intros Rr Room Tail (s & W & G & t & F & A & -> & Cap).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds r (p4 P) KE 1 q b s Rr Big (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia)) F)
    as (x & M & B & C).
 destruct s as [[[k hd] j] I]. destruct F as [(-> & Len & -> & _) _].
 destruct hd as [|h [|i l]];cbn in Len;try discriminate.
 destruct (head_margin _ _ _ _ _ M B L0) as (H & Low & High & Cost & Next & Ratio).
 destruct (counted_head q (S p) I h 0 ltac:(lia) H Low High Cost W G A (Lpin m) t 0inf)
    as (W1 & G1 & t1 & Rep0 & Run & Eq).
 rewrite Nat.add_0_r,lin3e44_reach.zeros_blank in Run.
 unfold counted. rewrite <-Tail. eexists. split;[exact Run|].
 exists (woke q (S p) I),W1,G1,t1. split.
 2: { split;[exact Rep0|]. split;[reflexivity|].
      unfold span in *. rewrite Nat.add_0_r in Eq. rewrite Eq, Nat2Z.inj_add. exact (Z.add_le_mono _ _ _ _ Cap (Z.le_refl _)). }
 split.
 - unfold woke,fits. rewrite head_res. unfold new_res,bokP. destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
 - exists (frzM KE x (frzroom KE (S p))). split;[exact Next|].
   unfold keep,frzM in *. cbn [isV] in *. change (initialK false) with KE in C. lin3xs6_rel.resc.
Qed.
End lin3i44_wake.

Module lin3i42_word.
Import lin3e0_fastphi lin3e17_val lin3e107_sweep lin3e111_int lin3e707_train lin3e707_cost lin3e714_step lin3e105_skel lin3e714_reserve lin3e714_train
 lin3e740_train lin3e740_end lin3e734_hold lin3e741_train lin3e93_sweep.
Local Opaque lin3e111_marg.BQ vfrzX vmk vend p4.
Lemma wake_trainR r P q p s :
 (1<=r)%Z -> trainRoom P q p -> margin r (p4 P) KE 0 (S q) 4 s ->
 exists a,vobjX s (lastTrain P p)=Some a /\
 margin r (p4 P) K1 0 (bareEnd q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Rr (L & D & Q & U) F.
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as B.
 destruct (bank_marker r (p4 P) KE 0 (S q) 4 s (6*LpF p) Rr
   (small_cost P (S q) ltac:(lia) ltac:(unfold limit in Y;lia)) B ltac:(lia) ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P ltac:(lia)))) as (a & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE 0 p Rr ltac:(lia) ltac:(discriminate) ltac:(lia) (S (S q)) a ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S (S q)+p) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (variable_false r (p4 P) (S (S q)+p) u (N.of_nat (finishPay P)) Rr B ltac:(lia) C ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - unfold bareEnd. replace (q+p+4) with (S (S q)+p+2) by lia. exact Good.
Qed.
End lin3i42_word.

Module lin3v11_wordall.
Import lin3r_rules lin3b2_rle lin3e51_sweepv lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e740_train lin3e93_frz lin3e626_kind
 lin3e741_train lin3e740_test lin3e684_advance lin3e721_fund lin3e757_bound lin3e756_wide lin3e618_counter lin3e221_loop lin3e216_room lin3e213_train
 lin3e681_map lin3e769_width lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend funded paidEnd afterSweep.
Theorem word_allG r early m j P q p b R c :
 let u:=bareEnd q p in
 (1<=r<=r)%Z ->
 3<=m -> trainRoom P q p -> paidEnd m u -> funded m true u ->
 c0 -[tm]->+ c -> suffix PlainB p=den R 0inf -> sweepRoom m j early true u P ->
 lin3i44_wake.measuredRearR r (upperLimit (level m) j early) m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m true u T I dst /\
 Wide m true u (outGap m true u T I) (outDigit true T I) j (outputRoute j early) dst.
Proof.
 intros u Rr M Room Pay Size Start Tail Bound H.
 destruct (lin3i44_wake.measure_wakeR r _ m P q p b R c ltac:(lia) Room Tail H) as (mid & S0 & s & W & G & t & F & A & -> & Cap).
 destruct (lin3i42_word.wake_trainR r _ _ _ _ ltac:(lia) Room F) as (a & E & B).
 destruct (vobjXC_ok s (lastTrain P p) a E W G A (Lpin m) t 0inf)
   as (W1 & G1 & t1 & Rep0 & Run & Eq).
 assert (V:fbehind (S p) 0 0inf=objsV [lastTrain P p] 0inf).
 { unfold fbehind,lastTrain. cbn [objsV map]. rewrite !lin3e44_reach.zeros_blank,dts_dtsN. reflexivity. }
 unfold counted in S0. rewrite V in S0.
 pose proof (evstep_trans _ _ _ _ S0 Run) as Path.
 pose proof (word_length P q p Room) as WL.
 destruct Room as (L & D & Q & U).
 assert (Y:u<=limit P) by (unfold u,bareEnd,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 destruct a as [[[kind hd] y] I].
 assert (K:kind=K1 /\ hd=[] /\ y=u).
 { destruct B as [ (K & L0 & J & _) _]. destruct hd;[auto|discriminate]. }
 destruct K as (-> & -> & ->).
 destruct (lin3v11_word.frozen_stepG r m u I W1 G1 t1 P _ Rr M ltac:(lia) Y Pay Size B Rep0
   (progress_evstep_trans _ _ _ _ Start Path)) as (dst & Move & End).
 set (T:=span (K1,[],u,I) W1 G1 t1).
 exists dst,T,I. split;[exact (evstep_progress_trans _ _ _ _ Path Move)|]. split;[exact End|].
 refine (span_all m j early true u P T I dst Bound _ _ End).
 - set (e:=upperLimit (level m) j early) in *.
   pose proof (scale_room m j early _ _ _ Bound) as Scale. fold e in Scale.
   pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X. rewrite !fourS in X.
   unfold T,span in *. rewrite Eq. rewrite fbL_len in Cap.
   cbn [lastTrain olen1]. rewrite Nat2N.id.
   replace (e-4) with (S (e-5)) by lia. rewrite fourS. lia.
 - exact (counter_bound s W G t _ _ K1 [] u I A (vobjXC_ok _ _ _ E)).
Qed.
End lin3v11_wordall.
