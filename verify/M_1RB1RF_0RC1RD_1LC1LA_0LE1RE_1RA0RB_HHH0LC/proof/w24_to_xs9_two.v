(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start
 e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e289_to_f80_f31_ten e30_to_e40_chk e318_to_e675_turn e343_to_e695_law
 e39_to_w08_pow e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e51_to_e93_frz e547_to_h17_limit e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent
 e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot e742_to_v05_band e74_to_e196_spill
 e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step ex1_to_ya1_cond f02_to_zq_fold f14_to_v07_marg f14_to_v16_word
 f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop h68_to_x12_v_i40_rows i03_to_v13_slot i04_to_v06_grow i12_to_w12_guards i24_to_x05_three
 i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v19_to_w37_seed w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w14_to_xf5_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w24_slot.
Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e111_int lin3e111_marg lin3e525_tick lin3e707_train
 lin3e714_reserve lin3e257_budget lin3e105_skel lin3e729_slots lin3f10_guard lin3f23_read lin3e723_train lin3e707_cost lin3f27_link lin3f14_frozen
 lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3e93_sweep lin3e714_train lin3e718_object.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Lemma train_from_V r P h q s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> margin r (p4 P) KV h (S q) 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 P) KE h (q+P+1) 2 d.
Proof.
 intros R0 L Q U H.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct G as [Ga Gb]. pose proof (big_price P L) as Y.
 pose proof (small_cost P (S q) L ltac:(unfold limit in U;lia)) as S0.
 destruct (lin3v13_slot.rejoin_any r (p4 P) h (S q) s (sixGap P) R0 Y S0 ltac:(lia) H ltac:(lia) ltac:(lia)) as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. fold (sixGap P) in E.
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P KE h P ltac:(lia) L ltac:(discriminate) (le_n _) (S q) a ltac:(lia) ltac:(lia) V).
Qed.
Theorem word_from_V r X P q s G g :
 let p:=2*P+3 in let Y:=p4 (Pnx P) in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 128<=P -> Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 (BQ (S q)<=Z.of_N G<=64*p4 (2*P+4))%Z -> rN G=1 ->
 bchk p g=true -> (BQ (S q+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 margin r X KV 0 (S q) 3 s ->
 exists a b,vmk s G=Some a /\ vitemV a (Bword P g)=Some b /\
  margin (r+2) Y K1 1 (q+p+3) (rN (g-bneed p)) b.
Proof.
 intros p Y R0 R2 X0 L Q U [Gl Gu] Gr Chk Gp H.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (upper_room P (S q) L ltac:(unfold p in U;lia)) as (Rm & Sc & Bq).
 fold p in Rm,Sc.
 pose proof (big_price (2*P+4) ltac:(lia)) as X1.
 pose proof (lift_any r X (2*P+4) KV 0 (S q) 3 s R0 X0 ltac:(lia) H) as H1.
 destruct (lin3v13_slot.rejoin_any (r+1) _ 0 (S q) s G ltac:(unfold rOK in R1;lia) X1 Bq ltac:(lia) H1 Gl ltac:(lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (frozen_one (r+1) _ 0 (S q) p a g R1 X1 ltac:(lia) Rm Sc Chk H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 assert (Lm:limit (2*P+1)<=limit (2*P+4)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 assert (Lim:S q+p<=limit (2*P+4)) by lia.
 destruct (units_from (r+1) (2*P+4) 1 (S q) 0 c p R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (lift_any (r+1) (p4 (2*P+4)) (Pnx P) KE 1 (S q+p) 2 d R1 ltac:(lia) ltac:(unfold Pnx,p;lia) Last) as Last2.
 replace (r+1+1)%Z with (r+2)%Z in Last2 by lia.
 destruct (end_false (r+2)%Z _ 1 (S q+p) d (g-bneed p)%N R2 (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(lia) Gp Last2) as (y & O & End).
 exists a,y. split;[exact Mk|]. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+p+3) with (S q+p+2) by lia. exact End.
Qed.
Lemma word_slot_V mg P G g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> lin3f27_link.bigGap P G -> lin3f27_link.wordOK P g ->
 Z.to_nat (mg-536870911)+(2*P+39)<=q -> q+2*P+4<=limit (2*P+1) ->
 frontAt mg P FV (S q) s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+2*P+6) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L (Gl & Gu & Gr) (Chk & Wl & Wu & Wr) Q Lim H.
 destruct (word_from_V mg (p4 P) P q s G g R0 R2 (p4_nonneg P) L Q ltac:(lia)
   (conj (Gl (S q) ltac:(lia)) Gu) Gr Chk (conj (Wl (S q+(2*P+3)) ltac:(lia)) Wu) H) as (a & e & Mk & It & End).
 rewrite Wr in End.
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[replace (q+2*P+6) with (q+(2*P+3)+3) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma fee_from_V mg P y q s :
 rOK mg -> 128<=P -> lin3f54_fee.feeOK2 P y -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P FV (S q) s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) FV (q+P+4) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (Fl & Fu & Fr) Q Lim H.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (train_from_V mg P 0 q s R L ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (small_cost (Pnx P) (q+P+1) ltac:(unfold Pnx;lia)
   ltac:(pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia));change ((4*Pnx P+16)^2) with (limit (Pnx P));lia)) as S0.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 pose proof (Fl (q+P+1) ltac:(lia)) as A.
 replace (q+P+4) with (3+(q+P+1)) by lia.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) ltac:(lia)
   S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
 rewrite Fr in V.
 assert (O:vobj s (OA (sixGap P::dtsN P) y)=Some u) by (cbn [vobj];rewrite Tr;exact F).
 do 2 eexists. exists u. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact V|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Theorem pair_from_V mg P y g q s :
 rOK mg -> 128<=P -> lin3h97_link.pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P FV (S q) s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) F1 (q+3*P+7) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (train_from_V mg P 0 q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (lin3i24_pair.word_plain (mg+1) P (q+P+4) b g ltac:(lia) Ch WE ltac:(lia) Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[unfold frontAt;cbn [fK fH];replace (q+3*P+7) with (q+P+4+2*P+3) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
Definition slotOK P (v:lin3e257_budget.fields) :=
 lin3f54_fee.botGuard2 P FE v \/
 exists nn y g,v=(nn,sixGap P,Some y,Some g) /\ lin3h97_link.pairOK P y g.
Theorem slot_from_V mg P v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> slotOK P v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P FV (S q) s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ q<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 destruct G as [G|(nn & y & g & -> & W)].
 - destruct v as [[[n G0] a] b]. destruct a as [y|],b as [g|].
   + destruct G as (E & _). discriminate E.
   + destruct G as (_ & -> & Fee).
     destruct (fee_from_V mg P y q s R0 L Fee Q Lim H) as (o & l & e & Run & M & D).
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
   + destruct G as (_ & Gb & W).
     destruct (word_slot_V mg P G0 g q s R0 R2 L Gb W ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (o & l & e & Run & M & D).
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
   + destruct (lin3f80_f27_link.bottom_zero mg P FV G0 (S q) s R0 L G ltac:(lia) ltac:(lia) H) as (o & l & e & Run & _ & M & D).
     cbn [lin3f27_link.gapAdj lin3f27_link.afterGaps] in M.
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (pair_from_V mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e,(q+3*P+7). split;[exact Run|]. split.
   + refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
   + split;[lia|exact D].
Qed.
Theorem slot_from_E mg P v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> slotOK P v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P FE q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ q<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct G as [G|(nn & y & g & -> & W)].
 - destruct (lin3f80_f54_fee.bottom_link2 mg P FE v q s R0 R2 L G (lin3f31_ten.botRoom_weak P v (q-Z.to_nat (mg-536870912)) ltac:(lia)) Lim H)
     as (o & l & e & q' & Run & M & B & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (lin3i24_link.pair_plain mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e,(q+3*P+7). split;[exact Run|]. split.
   + refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
   + split;[lia|exact D].
Qed.
End lin3w24_slot.

Module lin3w24_tight.
Import List lin3e108_l1 lin3e573_order lin3e594_prefix lin3e548_cut lin3e664_head lin3e695_low lin3e717_paid lin3e566_core lin3e565_seed
 lin3e722_price lin3e734_room lin3e718_object lin3f17_item lin3e41_tow lin3e42_fast lin3e221_loop lin3r_rules lin3b2_rle lin3e9_unit lin3e227_upper
 lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f10_guard lin3e714_train lin3e696_law lin3e716_rear lin3f20_seed lin3e38_lvl
 lin3e437_six lin3e554_source lin3e668_law lin3f17_row lin3e728_guard lin3f26_base lin3e729_slots lin3e93_sweep lin3e20_zone lin3e756_wide
 lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f56_shape lin3e570_row lin3e695_drop lin3e659_bound lin3e729_caller lin3e716_iter
 lin3e675_zero lin3e40_w4 lin3e663_drift lin3e663_rate lin3f27_fold lin3e653_start lin3e565_tail lin3f71_body lin3e725_tag lin3f40_pay lin3f27_link
 lin3f54_fee lin3e695_line lin3e726_lean lin3e726_paid lin3v19_hbot.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Section Last.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:paidOK d r u0.
Hypothesis Hmid:midOK d r u0.
Hypothesis Hend:leanOK d r u0.
Lemma row_last mg u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 lin3f17_row.rowAt mg P false q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE (q+P+3+(m-h)) e \/ frontAt mg P FV (S (q+P+3+(m-h))) e) /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H Keep G Q V A.
 pose proof Keep as (_ & Fit & F & X & _). unfold lin3e675_zero.fitsRow in Fit. cbv zeta in Fit. fold h in Fit.
 destruct (Z_le_gt_dec (tollL P) (valueAt d r u h)) as [Pay|Lean].
 - assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=true) by (apply Z.leb_le;exact Pay).
   destruct (Nat.lt_ge_cases h m) as [Lt|Ge].
   + destruct (lin3f80_f26_generic.row_paid_c d r u0 Hreg Hpaid mg false u m q s R U H Lt G Q V Pay A)
       as (obj & len & e & Run & M & I).
     rewrite Nat.add_0_r in M. exists obj,len,e. split;[exact Run|]. split;[left;exact M|].
     intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
   + assert (Em:h=m) by (destruct Fit as [J|[J _]];lia).
     pose proof (Hpaid u (q+P+1) U H ltac:(fold P;(clear - Ge P V h;lia)) Pay) as E.
     destruct (lin3f17_item.paid_train mg _ _ R (lin3f17_row.rowK_ok false) P q s Hreg Q ltac:(lia) A) as (a & Tr & Va).
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+1) R Hreg ltac:(lia) ltac:(lia) E Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+1)) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost.
       destruct (lin3f80_f26_generic.row_remaining d r u m h G) as [Len _].
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       unfold paidRear. fold P. rewrite (view_unit [sixGap P] P _ (trailRuns [] B) ltac:(clear - Ge Hreg P h;lia)). reflexivity.
 - assert (Cost2:(valueAt d r u h<tollL P)%Z) by lia.
   assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=false) by (apply Z.leb_gt;exact Cost2).
   assert (Lt:h<m).
   { destruct Fit as [J|[_ J]];[exact J|]. exfalso. unfold lin3e664_head.pays in J. cbv zeta in J. fold h P in J. lia. }
   pose proof (proj2 (aligned_drop d _ Hlined X (conj F Cost2))) as D.
   destruct (lin3f80_f26_generic.row_remaining d r u m (S h) G) as [Len T].
   destruct (Nat.eq_dec (S h) m) as [Em|Ne].
   + set (p:=fall d (valueAt d r u h)) in *. set (x:=valueAt d r u h) in *.
     assert (E:(AP P<x<tollL P)%Z) by exact (conj F Cost2).
     set (j:=P-p-1).
     assert (Fp:1<=p<P) by exact (proj1 D).
     pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as Gm.
     destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
     set (t:=Z.to_N (3*(tollL P-x)+14)).
     assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;fold h P x in Z0;lia).
     assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;(clear - E Em Fp P h p t x;lia)).
     destruct (lin3f17_item.lean_train mg _ _ R (lin3f17_row.rowK_ok false) P p q s t Hreg Fp Q ltac:(clear - Em Fp P V Z4 h p t x;lia) A Z4 Z1 Gm)
       as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+2) R Hreg ltac:(clear - Em Fp Hreg P Q Z4 h p t;lia) ltac:(clear - Em Fp P V Z4 h p t x;lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+2)) by (clear - Em Fp P Z4 h p t x;lia). exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;(clear - Em Fp P Z4 h p t x;lia))).
       change (leanRear d r u h p (trailRuns [] B)) with (trailRuns [sixGap P] (lin3e108_l1.leanRuns p j t (Z.to_N (Z.of_N (lin3e657_gap.gapAt d r u h)-4*(tollL P-x)-12)) (trailRuns [] B))).
       unfold lin3e108_l1.leanRuns. refine (eq_trans (f_equal (fun z=>den z 0inf) (((fun g L p a R=>eq_refl):forall g L p a R,trailRuns [g] (trailRuns L (lin3e12_ret.trRuns (lin3e12_place.dtr p) (lin3e12_ret.endRuns a R)))=trailRuns (g::L) (runsA p (Some a) R)) _ _ _ _ _)) _).
       rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns [] B) ltac:(lia)). reflexivity.
   + set (gs:=skipn (S h) (passGaps d r u m)) in *.
     destruct (lin3f80_f26_generic.row_lean_c d r u0 Hreg Hmid Hend mg false u q s (fall d (valueAt d r u h)) gs R U ltac:(clear - Len Lt Ne gs h;lia) T Q
       ltac:(fold h P;(clear - Len Lt Ne P V gs h;lia)) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * left. replace (q+P+3+(m-h)) with (q+P+4+length gs+0) by (rewrite Len;lia). exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Definition layersOK u m t :=
 let h:=wideMarker d r u in
 0<h /\ h<=m /\ canKeep d r u m /\ pricesFit d r u m /\ lin3f80_f26_generic.row_guards d r (S u) h t.
Lemma guards_saved u m t : lin3f80_f26_generic.row_guards d r u m t -> savedCount d r u m t<=m.
Proof.
 induction t as [|t IH];intro S0;[exact (le_n _)|].
 pose proof (proj1 (proj2 (S0 t ltac:(lia)))) as X.
 specialize (IH (fun a J=>S0 a ltac:(lia))). cbn [savedCount]. lia.
Qed.
Theorem row_rewind_any mg u m t (f:bool) w s :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> layersOK u m (S t) ->
 64<=w -> w+S (S t)*(P+3)+m+1+(if f then 1 else 0)<=limit P ->
 lin3f17_row.rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE y e \/ frontAt mg P FV (S y) e) /\
  w+S (S t)*(P+3)<=y<=w+S (S t)*(P+3)+m+(if f then 1 else 0) /\
  forall B,den (rearAfter d r u m (S (S t)) B) 0inf=obj (den B 0inf).
Proof.
 intros P R U (H & Hm & Keep & Fit & Sw) Q L A. set (h:=wideMarker d r u) in *.
 pose proof (guards_saved _ _ _ Sw) as Sv.
 rewrite Nat.mul_succ_l in L.
 destruct (lin3f80_f26_generic.row_rewind_c d r u0 Hreg Hlined Hpaid Hmid Hend mg (S u) h (S t) R ltac:(lia) Sw f w s Q
   ltac:(fold P;lia) A) as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold P in Rw,Y. cbv iota in Rw,Y.
 destruct (row_last mg u m y1 e1 R U H Keep Fit ltac:(lia) ltac:(fold h P;lia) Rw) as (o2 & l2 & e2 & Run2 & End & I2).
 fold h P in End.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|].
 intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
End Last.
Theorem body_any mg d r u a v (f:bool) lo hi q s :
 let P:=dP d in let t:=S (S a) in
 rOK mg -> rOK (mg+2) -> 128<=P -> linedUp d -> paidOK d r u -> midOK d r u -> leanOK d r u ->
 layersOK d r u (u/2) (S a) -> lin3w24_slot.slotOK P v ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+36)<=lo+t*(P+3) -> hi+t*(P+3)+u/2+3*P+14<=limit P ->
 lo<=q<=hi -> lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t R0 R2 L Ln Hp Hm He Ly Sl Lo Mid Hi Q H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (row_rewind_any d r u L Ln Hp Hm He mg u (u/2) a f q s R1 (le_n u) Ly ltac:(lia)
   ltac:(fold P t;destruct f;lia) H) as (o2 & l2 & e2 & y & Run2 & End & Sz & D2).
 fold P t in End,Sz,D2.
 assert (B:exists o l e q',lin3f79_base.StepOKL e2 o l e /\
   frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\
   forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M|M].
   - exact (lin3w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(destruct f;lia) M).
   - exact (lin3w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(clear - Mid P Q Sz t;lia) ltac:(destruct f;(clear - Hi P Q Sz t;lia)) M). }
 destruct B as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[destruct f;lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Definition endsPaid k C :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 2<=x/2 /\ (tollL (dP d)<=valueAt d r x (x/2))%Z /\ (valueAt d r (finalCall C) 0<=AP (dP d))%Z.
(* the first turns of a paid row two from its date x, up to any date m where marker 0 is saved *)
Theorem paid_layers k m : let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in 7<=k -> 2<=x/2 -> (tollL (dP d)<=valueAt d r x (x/2))%Z -> (valueAt d r m 0<=lin3e9_unit.AP (dP d))%Z -> x<m ->
 layersOK d r x (x/2) (m-x).
Proof.
 intros d r x K A B E Tp.
 pose proof (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X. destruct (lin3e726_cap.second_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. fold d r in V,Rap.
 assert (At:(lin3e9_unit.AP (dP d)<tollL (dP d))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 Rap))))).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) ltac:(lia)) as [U L].
 assert (Fit:lin3e675_zero.fitsRow d r x (x/2)).
 { unfold lin3e675_zero.fitsRow. cbv zeta. destruct (Nat.eq_dec (wideMarker d r x) (x/2)) as [Q|Q];[right|left;lia].
   split;[lia|]. unfold lin3e664_head.pays. cbv zeta. rewrite Q. exact B. }
 pose proof (Nat.Div0.mul_div_le x 2).
 pose proof (lin3e716_iter.keep_later d r x (x/2) 1 V eq_refl Rap (lin3e665_early.later_second k x (PeanoNat.Nat.lt_le_incl _ _ K) X) ltac:(lia) Fit U (lin3e695_low.second_marks k x (PeanoNat.Nat.lt_le_incl _ _ K) X)) as Next.
 assert (Pos:forall a,x+a<=m -> 0<wideMarker d r (x+a)).
 { intros a J. pose proof (proj1 (proj2 (proj2 (Next a)))) as G. unfold lin3e663_drift.forced in G. destruct (wideMarker d r (x+a)) eqn:Z;[|lia].
   pose proof (lin3e573_order.mark_order d r (x+a) 0 m 0 (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)). lia. }
 unfold layersOK. cbv zeta. pose proof (Next 0) as N0. cbn [savedCount] in N0. rewrite Nat.add_0_r in N0.
 split;[specialize (Pos 0 ltac:(lia));rewrite Nat.add_0_r in Pos;exact Pos|]. split;[exact L|].
 split;[exact N0|]. split;[exact (lin3e728_guard.original_tags k K)|].
 intros a J. cbv zeta. rewrite <-(lin3w14_rewind.saved_shift d r x (x/2) a). replace (S x+a) with (x+S a) by lia.
 pose proof (Pos (S a) ltac:(lia)) as Z. split;[exact Z|]. split;[|split;[exact (Next (S a))|]].
 - cbn [savedCount]. pose proof (proj2 (lin3e663_drift.next_bar d r (x+a) 1 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl (proj1 (proj2 (proj2 (Next a)))))) as D.
   change (lin3e663_rate.retreat 1) with 73 in D. rewrite (Nat.add_succ_r x a) in Z |- *. lia.
 - cbn [savedCount]. rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d r (x+a) (lin3e725_tag.plain_second k (PeanoNat.Nat.lt_le_incl _ _ K))).
Qed.
Definition secondEndsP n : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let m:=finalCall C in let x:=horizonX k in
 5<=S (m-x) /\ endsPaid k C.
Theorem second_slot k :
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 7<=k -> lin3w24_slot.slotOK (dP d) (returnFields d r2 x).
Proof.
 intros d r2 x K.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r2 in Pl.
 pose proof (lin3e734_room.old_enough k K) as Old. fold x in Old.
 assert (Rg:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (third_tail x ltac:(lia)) as T0. pose proof (Nat.div_mod x 4 ltac:(lia)) as Dv.
 pose proof (Nat.mod_upper_bound x 4 ltac:(lia)) as Mb.
 assert (Cs:x mod 4=0 \/ x mod 4=1 \/ x mod 4=2 \/ x mod 4=3) by lia.
 destruct Cs as [D|[D|[D|D]]].
 - right. set (j:=thirdLength x).
   assert (Y:x=thirdDate j+3) by (unfold j,thirdDate in *;lia).
   assert (Pay:forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r2 i)).
   { intros i I. apply (lin3f26_base.second_early k i K);[lia|]. fold x. lia. }
   destruct (lin3i49_form.slot_pair d r2 j Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Pay) as [OK _].
   pose proof (lin3i49_form.ret_cut d r2 j 3 ltac:(lia)) as E.
   rewrite (lin3i43_slots.fields_pair d r2 j (lin3e40_w4.lamT_ge 1)),<-Y in E.
   rewrite <-Y,E in OK. destruct OK as (_ & _ & G).
   do 3 eexists. split;[exact E|exact G].
 - left. assert (Y:x=thirdDate (thirdLength x)) by (unfold thirdDate in *;lia).
   refine (lin3f56_shape.bot_none d r2 x _ Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
   intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|]. fold x. clear -I. lia.
 - left. assert (Y:x=S (thirdDate (thirdLength x))) by (unfold thirdDate in *;lia).
   destruct (lin3f54_fee.phase_one_guard d r2 x FE Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y) as [G _].
   { intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|].
     fold x. clear -I Y. unfold localDate,thirdDate in *. lia. }
   exact (G ltac:(discriminate)).
 - left. assert (Y:x=S (S (thirdDate (thirdLength x)))) by (unfold thirdDate in *;lia).
   refine (lin3f56_shape.bot_word d r2 x Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
   intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|]. fold x. clear -I. lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_tight n z f :
 let k:=level n in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> secondEndsP n -> lin3v23_head.childSecondF n f (21+botMg v)%Z (botFront FE v).
Proof.
 intros k d r2 x v Kz (T5 & EF).
 set (C:=lin3e671_law.rootDate k) in *. set (P:=upperP k).
 set (m:=finalCall C). set (T:=S (m-x)).
 assert (K:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K))) as [XF _]. cbv zeta in XF. fold x C m in XF.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. clear - C Dv T5 k;lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (clear -C12 CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 fold k C m x in T5.
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP C12 CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 assert (Dt:m-x=S (m-x-1)) by (clear - T5 m x;lia).
 pose proof (paid_layers k m K (proj1 EF) (proj1 (proj2 EF)) (proj2 (proj2 EF)) ltac:(fold x;lia)) as Ly.
 fold d r2 m x in Ly. rewrite Dt in Ly.
 assert (ET:T=S (S (m-x-1))) by (unfold T;lia).
 pose proof (second_slot k K) as Sl. fold d r2 x in Sl.
 assert (P8:128<=Pnx P) by (unfold Pnx;pose proof (proj1 (regPL k 1 ltac:(lia))) as F0;change (976<=P) in F0;lia).
 unfold lin3v23_head.childSecondF. cbv zeta. fold k C P d r2 x m v.
 split;[pose proof (botMg_bound v);unfold rOK;lia|].
 intros q s Q M. fold T. rewrite ET in B,E |- *.
 destruct (body_any 21 d r2 x (m-x-1) v f _ _ q s ltac:(unfold rOK;(clear;lia)) ltac:(unfold rOK;(clear;lia)) P8 (second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))
   ltac:(intros v0 y h0 P0 x0 V;exact (second_paid_end k v0 y K V))
   ltac:(intros v0 y p h0 P0 x0 V;exact (second_lean_middle k v0 y p K V))
   ltac:(intros v0 y h0 P0 x0 D0 g V;exact (second_lean_end k v0 y K V))
   Ly Sl A B E Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
Local Opaque lin3e668_law.finalCall lin3e223_place.upperP.
End lin3w24_tight.

Module lin3w39_tight.
Import List lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e699_guard lin3f01_site lin3f10_guard
 lin3e714_reserve lin3e714_train lin3e707_token lin3e696_law lin3e786_fields lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law lin3f16_older
 lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end
 lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_site lin3w14_stop.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps rootBottom
 lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma root_bottom_T0 k U y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=0 ->
 Pnx P+36<=y -> y+3*P+12<=limit P ->
 (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  frontAt (19+1) (Pnx P) FE y' e' /\ y<=y'<=y+3*P+9 /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 M Y Lim [A|[_ A]].
 - exact (lin3v22_root.root_bottom_front k U 19 FE y e K L12 (or_introl (conj M eq_refl))
     ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Y Lim A).
 - pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
   pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
   destruct (lin3v22_root.root_guard_zero2 k C K F L12 M) as (Bg & Mg & Fr). fold P in Bg.
   destruct (lin3w24_slot.slot_from_V 19 P _ y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)
     ltac:(lia) (or_introl Bg) Y Lim A) as (obj & len & e' & y' & Run & End & W & Dn).
   rewrite Mg,Fr in End.
   exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[exact W|].
   rewrite (lin3i08_join.bottom_slots k U). exact (Dn _).
Qed.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
End lin3w39_tight.

Module lin3xs9_two.
(* Row two's visit at the bottom of the rows, when the register arrives as KV, at a root date 2 mod 4 (second_bottom_V). *)
Import lin3b2_rle lin3e20_zone lin3e223_place lin3e714_reserve lin3e714_train lin3e716_fields lin3e671_law lin3e668_law lin3e786_fields
 lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3f23_slots lin3f23_read lin3e93_sweep lin3f23_bottom.
Local Opaque lin3e27_geo.lam2 rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker p4 lin3e111_marg.BQ lin3h15_e505_pay.exitPay
 lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge lin3e288_reserve.save largeGap lin3e720_law.merged
 lin3e720_land.slots secondOut.
Theorem second_bottom_V r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let p:=2*P+3 in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 margin r X KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+p+3) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 assert (Q1:S q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C (S q) K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (lin3w24_slot.word_from_V r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold rootBottom. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
End lin3xs9_two.
