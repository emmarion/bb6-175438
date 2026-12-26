(* lin3ya4_seed0 (stage lin3ya4): EVERY ROOT OF THE CHILD OVER ANY BOTTOM, THE MARKER AN ARGUMENT.
   RootAt n0 u m B f lo : lin3ya4_rt1.RootAny with any marker m (there m = markerAt 2 C).
   at_any   : a RootAny root is one.   at_full : the full root (toll <= contact, not First).   at_empty : C even, contact <= AP.
   at_first : the First root without its seed gap (lin3f18_sweep.seedGap; with it lin3ya4_rt3.any_first): the turn at date C, which may put back one gap or none, is taken out of the sweep and into the body
              (lin3w14_rewind.rear_shift); the sweep starts at date C+1 with marker wideMarker(C); the bottom is then entered on KE, or on KV one step later (lin3w14_rewind.tightAtC).
   No level cap; no level, no step bound; not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require lin3ya4_rear0 lin3xi2_seed lin3xs4_roots lin3xs6_z_xq3_root lin3xs6_z_f80_f54_fee lin3v22_root lin3xs6_z_i06_rear lin3xs6_z_f27_link lin3f31_ten lin3w23_marker lin3x04_seed lin3w37_seed lin3e787_seed lin3f18_sweep lin3e696_law lin3f79_base lin3e729_slots lin3xs6_z_f10_guard lin3e259_index.
From L3 Require Import lin3e716_fields lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_fields lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3xs6_z_f10_guard lin3f23_slots lin3f23_read lin3xs6_z_f23_read lin3f23_bottom lin3f80_f23_bottom lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e671_law lin3e668_law lin3e716_fields lin3e786_fields lin3e35_kap lin3e38_lvl lin3e41_tow lin3e714_train lin3e720_land lin3e695_law.
Local Open Scope nat_scope.
Local Notation level := lin3e221_loop.level.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require lin3ya8_z_xt2_prod lin3ya4_car3 lin3e663_drift lin3e669_origin lin3e663_rate lin3e699_bound lin3e718_law lin3e696_room lin3e504_hist lin3e257_measured lin3f16_older lin3ya4_rt1 lin3ya6_parts lin3xt2_prod lin3w14_rewind lin3xs6_z_w14_rewind lin3xs6_z_w24_slot lin3xs6_z_x04_root lin3xs6_z_w41_root lin3xs6_z_x52_root lin3v15_empty lin3e670_initial lin3e696_last lin3xs4_product lin3v10_slot lin3i24_root lin3e716_iter lin3e716_rear lin3e719_rewind lin3e83_law lin3e695_law lin3f54_fee lin3e699_guard.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation KV := lin3e93_sweep.KV.
Local Notation rootFirst := lin3e695_law.rootFirst.
Section Bottom.
Local Opaque lin3e505_pay.exitPay lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge lin3e288_reserve.save.
Local Opaque largeGap lin3e720_law.merged lin3e720_land.slots.
(* lin3ya8_z_xs9_two.second_bottom_V and lin3ya8_z_xs9_three.third_bottom_V with secondOut replaced by any U *)
Theorem second_bottomBV r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let p:=2*P+3 in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 margin r X KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+p+3) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (Q1:S q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C (S q) K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (lin3xs6_z_w24_slot.word_from_V r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Theorem third_bottomBV r k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> 7<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r (p4 P) KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P R0 R2 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C K F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (lin3xs6_z_w24_slot.pair_from_V r P _ _ q s R0 L Pair Q Lim A) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[exact (lin3xs6_z_i06_rear.margin_mono (r+1) (r+2) _ _ _ _ _ _ ltac:(unfold rOK in R0;lia) (lin3f27_link.p4_nonneg _) End)|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End Bottom.
(* the bottom of a First root, entered on KE at y or on KV at y+1 *)
Definition arrive k y e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e \/ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Theorem bottom_reads k : 7<=k -> 12<=rootDate k -> exists f,forall U y e,Pnx (upperP k)+36<=y -> y+3*upperP k+12<=limit (upperP k) -> arrive k y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx (upperP k)) f y' e' /\ y<=y'<=y+3*upperP k+9 /\ den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros K C12. pose proof (lin3e671_law.root_date k K) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=upperP k) in L976.
 assert (KEs:forall f,lin3f54_fee.botGuard2 (upperP k) FE (slots k (rootDate k)) -> lin3f27_link.botMg (slots k (rootDate k))=1%Z -> lin3f27_link.botFront FE (slots k (rootDate k))=f ->
  forall U y e,Pnx (upperP k)+36<=y -> y+3*upperP k+12<=limit (upperP k) -> margin 19 (p4 (upperP k)) KE 0 y 3 e ->
  exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx (upperP k)) f y' e' /\ y<=y'<=y+3*upperP k+9 /\ den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf)).
 { intros f Bg Mg Fr U y e Y Lim A.
   destruct (lin3xs6_z_f80_f54_fee.bottom_link2 19 (upperP k) FE _ y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) Bg
     (lin3f31_ten.botRoom_weak (upperP k) (slots k (rootDate k)) (y-Z.to_nat (19-536870912)) ltac:(lia)) ltac:(lia) A) as (o & l & e' & y' & Run & M & W & D).
   rewrite Mg,Fr in M. exists o,l,e',y'. split;[exact Run|]. split;[exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M)|].
   split;[lia|]. rewrite lin3ya4_car3.bottom_slot. exact (D U). }
 assert (M4:rootDate k mod 4=0 \/ rootDate k mod 4=1 \/ rootDate k mod 4=2 \/ rootDate k mod 4=3) by (pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia));lia).
 destruct M4 as [M|[M|[M|M]]].
 - destruct (lin3v22_root.root_guard_zero2 k _ K F C12 M) as (Bg & Mg & Fr). exists FE. intros U y e Y Lim [A|A];[exact (KEs FE Bg Mg Fr U y e Y Lim A)|].
   destruct (lin3xs6_z_w24_slot.slot_from_V 19 (upperP k) _ y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)
     ltac:(lia) (or_introl Bg) Y Lim A) as (obj & len & e' & y' & Run & End & W & Dn). rewrite Mg,Fr in End.
   exists obj,len,e',y'. split;[exact Run|]. split;[exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) End)|]. split;[exact W|]. rewrite lin3ya4_car3.bottom_slot. exact (Dn U).
 - destruct (lin3v22_root.root_guard_one2 k _ K F C12 M) as (Bg & Mg & Fr). exists FV. intros U y e Y Lim [A|A];[exact (KEs FV Bg Mg Fr U y e Y Lim A)|].
   pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3v10_slot.slots_one k _ C12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg. destruct Bg as (_ & _ & Fee).
   destruct (lin3xs6_z_x04_root.bottom_feeV0 19 (upperP k) _ (S y) e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) Fee ltac:(lia) ltac:(lia) A) as (o2 & l2 & e2 & Run2 & M2 & D2).
   exists o2,l2,e2,(S y+upperP k+3). split;[exact Run2|]. split;[exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M2)|]. split;[lia|]. rewrite Bs. exact (D2 _).
 - exists F1. intros U y e Y Lim A. unfold Pnx in Y.
   assert (L2:y+(2*upperP k+3)+1<=limit (2*upperP k+1)) by (unfold limit in *;rewrite Nat.pow_2_r in *;nia).
   assert (R:exists o l e',lin3f79_base.StepOKL e o l e' /\ margin 21 (p4 (Pnx (upperP k))) K1 1 (y+(2*upperP k+3)+3) 3 e' /\ den (lin3xi2_seed.bottomB k U) 0inf=o (den U 0inf)).
   { destruct A as [A|A];[exact (lin3ya4_car3.second_bottomB 19 (p4 (upperP k)) k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) L2 A)
      |exact (second_bottomBV 19 (p4 (upperP k)) k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) L2 A)]. }
   destruct R as (o & l & e' & Run & Mg & D). exists o,l,e',(y+(2*upperP k+3)+3). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
 - exists F1. intros U y e Y Lim A.
   assert (R:exists o l e',lin3f79_base.StepOKL e o l e' /\ margin 21 (p4 (Pnx (upperP k))) K1 1 (y+3*upperP k+7) 3 e' /\ den (lin3xi2_seed.bottomB k U) 0inf=o (den U 0inf)).
   { destruct A as [A|A];[exact (lin3xs6_z_xq3_root.third_bottomB 19 (p4 (upperP k)) k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) ltac:(lia) A)
      |exact (third_bottomBV 19 k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) K C12 M ltac:(lia) ltac:(lia) A)]. }
   destruct R as (o & l & e' & Run & Mg & D). exists o,l,e',(y+3*upperP k+7). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
(* ---- A ROOT OVER ANY BOTTOM, ANY MARKER *)
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation due := lin3e504_hist.due.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation P0K := lin3e35_kap.P0K.
Definition RootAt n0 u m B f lo : Prop := let k:=level (S n0) in let C:=rootDate k in
 ((u=C /\ lo=0) \/ (u=S C /\ lo=upperP k+3)) /\ lin3ya4_rear0.RootSweep k u m /\
 lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG u m B f) /\ lin3ya4_rt1.readU B f k lo (4*upperP k+13).
Theorem at_any n0 u B f lo : lin3ya4_rt1.RootAny n0 u B f lo -> RootAt n0 u (mk2 (rootDate (level (S n0)))) B f lo.
Proof.
 intros (Ul & Sw & L & Rd). split;[exact Ul|]. split;[exact Sw|]. split;[exact L|].
 intros U y e Y Lim Fr. destruct (Rd U y e Y Lim Fr) as (o & l & e' & y' & R & M & W & D). exists o,l,e',y'. split;[exact R|]. split;[exact M|]. split;[exact W|exact D].
Qed.
Section Roots.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (Pk:(64<=lin3e83_law.pK k)%Z) (C12:12<=C).
Lemma k7s : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma seed_sweep u m b : lin3e696_law.rootCase k C -> lin3f18_sweep.seedGap k -> lin3e787_seed.seedAt k []=(u,m,b) -> lin3ya4_rear0.RootSweep k u m.
Proof.
 intros Rc Sg Sd. pose proof k7s as K. pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 destruct (lin3x04_seed.seed_sweep_pos k [] _ _ b K Lm Rc Sg Sd) as (A & B & D & E).
 split;[exact A|]. split;[exact B|]. split;[exact D|]. split;[exact E|]. intro Ln.
 destruct (lin3w37_seed.seed_sweep_next k [] _ _ b K Ln Rc Sg Sd) as (_ & _ & _ & _ & H & _). exact H.
Qed.
Lemma mono20 X q s f : lin3xs6_z_e714_reserve.margin 20 (p4 (Pnx P)) X f q 3 s -> lin3xs6_z_e714_reserve.margin 21 (p4 (Pnx P)) X f q 3 s.
Proof. exact (lin3xs6_z_i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _)). Qed.
(* EMPTY *)
Theorem at_empty : lin3e670_initial.rootEmpty k C -> exists B f,RootAt n0 (S C) (S (mk2 C)) B f (P+3).
Proof.
 intro E. pose proof k7s as K. destruct (lin3v15_empty.empty_not_first k C K E) as (NF & NU). pose proof (proj1 E) as Ev.
 assert (M:C mod 4=0 \/ C mod 4=2) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));lia).
 assert (Sw:lin3ya4_rear0.RootSweep k (S C) (S (mk2 C))).
 { destruct (slots k C) as [[[a G] x] b] eqn:Es. eapply (seed_sweep (S C) (S (mk2 C))).
   - right. right. exact E.
   - intro X. contradiction.
   - unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|]. rewrite Es. reflexivity. }
 assert (L:forall f,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (S (mk2 C)) (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k)) f)) by (intros f B c At;exact (proj2 (lin3xs4_roots.void_law n0 z Kz f E) B c At)).
 exists (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k)). destruct M as [M|M];[exists FV|exists F1];(split;[right;split;reflexivity|]);(split;[exact Sw|]);(split;[exact (L _)|]);intros U y e Y Lim A.
 - destruct (lin3xs6_z_x04_root.empty_bottom k y e K E C12 M Y ltac:(lia) A) as (o & l & e' & R & Mg & D). exists o,l,e',(y+P+4). split;[exact R|]. split;[exact (mono20 _ _ _ _ Mg)|]. split;[lia|exact (D U)].
 - destruct (lin3xs6_z_x52_root.empty_bottom2 k y e K E C12 M Y ltac:(lia) A) as (o & l & e' & R & Mg & D). exists o,l,e',(y+3*P+7). split;[exact R|]. split;[exact (mono20 _ _ _ _ Mg)|]. split;[lia|exact (D U)].
Qed.
(* FULL *)
Theorem at_full : ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=1 \/ C mod 4=3 -> exists B f,RootAt n0 (S C) (mk2 C) B f (P+3).
Proof.
 intros NF Fu M. pose proof k7s as K. pose proof (lin3e671_law.root_date k K) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (Sw:lin3ya4_rear0.RootSweep k (S C) (mk2 C)).
 { eapply (seed_sweep (S C) (mk2 C)).
   - right. left. exact Fu.
   - intro X. contradiction.
   - unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [_|X];[reflexivity|contradiction]. }
 set (B0:=fun U=>lin3e716_rear.paidRear (low k) (due k 0) C (mk2 C) (lin3xi2_seed.bottomB k U)).
 assert (L:forall f,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B0 f)).
 { intros f B c At. destruct (proj2 (lin3xs4_roots.extra_law n0 z Kz f NF Fu) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.extraR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site.
   unfold lin3ya8_z_xt2_prod.rearG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB]. unfold B0. cbv beta. rewrite lin3ya4_car3.bottom_slot. exact Site. }
 exists B0. destruct M as [M|M];[exists FV|exists F1];(split;[right;split;reflexivity|]);(split;[exact Sw|]);(split;[exact (L _)|]);intros U y e Y Lim A.
 - destruct (lin3xs6_z_x04_root.seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
   destruct (lin3v22_root.root_guard_one2 k C K F C12 M) as (Bg & _). pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3v10_slot.slots_one k C C12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg.
   destruct Bg as (_ & _ & Fee).
   destruct (lin3xs6_z_x04_root.bottom_feeV0 19 P _ (y+P+4) e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) Fee ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(y+P+4+P+3). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact (mono20 _ _ _ _ M2)|]. split;[lia|]. unfold B0. rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
 - destruct (lin3i24_root.third_facts k C K F C12 M) as (L3 & Pair).
   destruct (lin3xs6_z_x04_root.seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
   pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3i24_root.third_slots k C ltac:(lia) C12 M) in Bs.
   destruct (lin3xs6_z_w41_root.bottom_pairV0 19 P _ _ (y+P+4) e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L3 Pair ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(y+P+4+3*P+6). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact (mono20 _ _ _ _ M2)|]. split;[lia|]. unfold B0. rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
Qed.
(* FIRST without the seed gap: at most one gap is put back in the first turn *)
Local Notation h := (wideMarker (low k) (due k 0) C).
Lemma sweep_past : rootFirst k C -> lin3ya4_rear0.RootSweep k (S C) h /\ h<=mk2 C /\ C<lastTurn k.
Proof.
 intro First. pose proof k7s as K. pose proof (lin3w23_marker.last_marker k K Pk) as Lm. destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & Sw).
 set (d:=low k) in *. set (r:=due k 0) in *. set (m:=mk2 C) in *. set (q:=lastTurn k) in *.
 assert (Hm:h<=m) by (destruct Alt as [J|[J _]];fold d r;lia).
 assert (Case:lin3f18_sweep.seedCase k C m) by (left;split;[exact First|split;reflexivity]).
 destruct (lin3f18_sweep.seed_keep k C m K Case) as [Range Ready]. fold d r in Range,Ready. destruct (lin3e669_origin.bottom_ready k K) as [V A].
 assert (Gen:forall t,0<wideMarker d r (C+t) -> lin3e719_rewind.sweepable k (S C) h t).
 { intros t Pt. assert (Pos:forall a,a<=t -> 0<wideMarker d r (C+a)).
   { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.drift d r (C+a) 0 (t-a) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
     replace (C+a+(t-a)) with (C+t) in I by lia. lia. }
   intros a J. cbv zeta. fold d r. rewrite <-(lin3w14_rewind.saved_shift d r C m a). replace (S C+a) with (C+S a) by lia.
   split;[exact (Pos (S a) ltac:(lia))|]. split;[|split;[exact (Ready (S a))|]].
   - cbn [lin3e716_iter.savedCount]. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Zz. rewrite (Nat.add_succ_r C a) in Zz |- *. lia.
   - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_succ_r. exact (lin3e718_law.previous_valid k (C+a) K). }
 split;[|split;[exact Hm|exact Cq]]. split;[lia|]. pose proof (lin3f16_older.last_small k) as Ls.
 assert (C1:S C<q). { pose proof (lin3e696_room.room_past k C K (lin3e671_law.root_date k K)) as Rm. pose proof (proj1 (lin3e699_bound.turn_spec k K)) as Ts. fold q in Ts. lia. }
 split;[exact C1|]. split;[lia|]. split.
 - fold q. replace (S (q-S C)) with (q-C) by lia. exact Sw.
 - fold q. intro Ln. replace (S (S q-S C)) with (S q-C) by lia. apply Gen. replace (C+(S q-C)) with (S q) by lia. exact Ln.
Qed.
Theorem at_first : rootFirst k C -> ~lin3f18_sweep.seedGap k -> exists B f,RootAt n0 (S C) h B f (P+3).
Proof.
 intros First Ng. pose proof k7s as K. assert (Near:mk2 C<h+2) by (apply Nat.nle_gt;intro Q;apply Ng;unfold lin3f18_sweep.seedGap;cbv zeta;intros _;exact Q). pose proof (lin3w23_marker.last_marker k K Pk) as Lm. destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & _).
 destruct (sweep_past First) as (Sw & Hm & _). destruct (bottom_reads k K C12) as (f & Bot).
 set (B0:=fun U=>lin3e716_rear.putRear (low k) (due k 0) C (mk2 C) (lin3xi2_seed.bottomB k U)).
 exists B0,f. split;[right;split;reflexivity|]. split;[exact Sw|]. split.
 - intros B c At. destruct (proj2 (lin3xs4_roots.first_law n0 z Kz f First) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.firstR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site. rewrite <-lin3ya4_car3.bottom_slot in Site.
   unfold lin3ya8_z_xt2_prod.rearG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB]. rewrite lin3w14_rewind.rear_shift in Site. replace (S (lastTurn k-S C)) with (lastTurn k-C) by lia. exact Site.
 - intros U y e Y Lim A. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
   assert (Mp:mk2 C+20<=P) by (assert (Pf:P=4*(2*P0K k+2)+8) by reflexivity;clear -Pf Mb L976;lia).
   destruct (lin3xs6_z_w14_rewind.strip_last_c 19 k C (mk2 C) y e ltac:(lia) K (le_n _) H Alt Keep G ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o & l & e1 & Run & End & I).
   destruct (Bot U (y+P+3+(mk2 C-h)) e1 ltac:(lia) ltac:(lia) ltac:(destruct End as [End|[_ End]];[left;exact End|right;exact End])) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
   exists (fun x=>o (o2 x)),(l+l2),e2,y2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2)|]. split;[exact M2|]. split;[lia|]. unfold B0. rewrite I,D2. reflexivity.
Qed.
End Roots.
