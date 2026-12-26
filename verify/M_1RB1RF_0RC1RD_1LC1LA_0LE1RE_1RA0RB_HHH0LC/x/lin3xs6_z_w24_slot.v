(* lin3xs6_z_w24_slot: lin3w24_slot WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w24_slot. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e257_budget lin3e35_hcr lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e723_train lin3e729_slots lin3e731_render lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f79_base lin3f80_f27_link lin3xs6_z_f80_f27_link lin3f80_f54_fee lin3xs6_z_f80_f54_fee lin3h97_link lin3xs6_z_h97_link lin3i06_rear lin3xs6_z_i06_rear lin3i24_link lin3xs6_z_i24_link lin3i24_pair lin3xs6_z_i24_pair lin3v13_slot lin3xs6_z_v13_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e105_skel lin3e111_int lin3e111_marg lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e105_skel lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_train lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f14_frozen lin3xs6_z_f14_frozen lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object.
From L3 Require Import lin3w24_slot.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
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
 destruct (lin3xs6_z_v13_slot.rejoin_any r (p4 P) h (S q) s (sixGap P) R0 Y S0 ltac:(lia) H ltac:(lia) ltac:(lia)) as (a & E & V).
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
 destruct (lin3xs6_z_v13_slot.rejoin_any (r+1) _ 0 (S q) s G ltac:(unfold rOK in R1;lia) X1 Bq ltac:(lia) H1 Gl ltac:(lia)) as (a & Mk & H2).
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
 destruct (lin3xs6_z_i24_pair.word_plain (mg+1) P (q+P+4) b g ltac:(lia) Ch WE ltac:(lia) Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[unfold frontAt;cbn [fK fH];replace (q+3*P+7) with (q+P+4+2*P+3) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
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
   + destruct (lin3xs6_z_f80_f27_link.bottom_zero mg P FV G0 (S q) s R0 L G ltac:(lia) ltac:(lia) H) as (o & l & e & Run & _ & M & D).
     cbn [lin3f27_link.gapAdj lin3f27_link.afterGaps] in M.
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (pair_from_V mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e,(q+3*P+7). split;[exact Run|]. split.
   + refine (lin3xs6_z_i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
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
 - destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P FE v q s R0 R2 L G (lin3f31_ten.botRoom_weak P v (q-Z.to_nat (mg-536870912)) ltac:(lia)) Lim H)
     as (o & l & e & q' & Run & M & B & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (lin3xs6_z_i24_link.pair_plain mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e,(q+3*P+7). split;[exact Run|]. split.
   + refine (lin3xs6_z_i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
   + split;[lia|exact D].
Qed.
