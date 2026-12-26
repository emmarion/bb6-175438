(* lin3ya4_car3, by hand (stage lin3ya4): THE FIRST ROOT READ OVER ANY BOTTOM (what stands above the root row need not be an ordinary row two).
   lawB BB f k rb : lin3ya4_miss0.lawF without row two: the root's rear BB U read by the child's register, exit front f, for EVERY U.
   first_read     : the slot of a First root (lin3xi2_seed.bottomB), any residue of C mod 4: fronts FE, FV, F1, F1.
   sweep_first    : lin3ya4_rear0.RootSweep at date C with the marker of date C, at a First root with the seed gap (lin3f18_sweep.seedGap).
   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require lin3ya4_rear0 lin3xi2_seed lin3xs4_roots lin3xs6_z_xq3_root lin3xs6_z_f80_f23_bottom lin3xs6_z_f80_f54_fee lin3v22_root lin3xs6_z_i06_rear lin3xs6_z_f27_link lin3f31_ten lin3w23_marker lin3x04_seed lin3w37_seed lin3e787_seed
 lin3f18_sweep lin3e696_law lin3f23_bottom lin3f23_slots lin3e786_fields lin3xs6_z_f23_read lin3f79_base lin3e729_slots lin3xs6_z_f10_guard lin3e259_index lin3xu0_row.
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
Definition lawB (BB:list run->list run) (f:lin3f27_link.front) k rb : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt 19 P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx P) f y' e' /\ y<=y'<=y+rb /\ den (BB U) 0inf=obj (den U 0inf).
Section Two.
Local Opaque lin3e505_pay.exitPay lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge lin3e288_reserve.save.
Local Opaque largeGap lin3e720_law.merged lin3e720_land.slots.
(* lin3xs6_z_f80_f23_bottom.second_bottom with secondOut replaced by any U *)
Theorem second_bottomB r X k U q s :
 let C:=rootDate k in let P:=upperP k in let p:=2*P+3 in
 lin3xs6_z_f10_guard.rOK r -> lin3xs6_z_f10_guard.rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 lin3xs6_z_e714_reserve.margin r X lin3e93_sweep.KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3xs6_z_e714_reserve.margin (r+2) (lin3e93_sweep.p4 (Pnx P)) lin3e93_sweep.K1 1 (q+p+3) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (Q1:q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C q K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (large_word r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
End Two.
Lemma bottom_slot k B : lin3xi2_seed.bottomB k B=lin3e729_slots.slotRuns (upperP k) (slots k (rootDate k)) B.
Proof. unfold lin3xi2_seed.bottomB,originalRear,lin3e729_slots.slotRuns. cbv zeta. destruct (slots k (rootDate k)) as [[[a G] x] b]. reflexivity. Qed.
Theorem first_read k : 7<=k -> 12<=rootDate k -> exists f,lawB (lin3xi2_seed.bottomB k) f k (3*upperP k+9).
Proof.
 intros K C12. pose proof (lin3e671_law.root_date k K) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=upperP k) in L976.
 assert (Sl:forall f,lin3f54_fee.botGuard2 (upperP k) FE (slots k (rootDate k)) -> lin3f27_link.botMg (slots k (rootDate k))=1%Z -> lin3f27_link.botFront FE (slots k (rootDate k))=f -> lawB (lin3xi2_seed.bottomB k) f k (3*upperP k+9)).
 { intros f Bg Mg Fr. unfold lawB. cbv zeta. intros U y e Y Lim A.
   destruct (lin3xs6_z_f80_f54_fee.bottom_link2 19 (upperP k) FE _ y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) Bg
     (lin3f31_ten.botRoom_weak (upperP k) (slots k (rootDate k)) (y-Z.to_nat (19-536870912)) ltac:(lia)) ltac:(lia) A) as (o & l & e' & y' & Run & M & W & D).
   rewrite Mg,Fr in M. exists o,l,e',y'. split;[exact Run|]. split;[exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M)|].
   split;[lia|]. rewrite bottom_slot. exact (D U). }
 assert (M4:rootDate k mod 4=0 \/ rootDate k mod 4=1 \/ rootDate k mod 4=2 \/ rootDate k mod 4=3) by (pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia));lia).
 destruct M4 as [M|[M|[M|M]]].
 - destruct (lin3v22_root.root_guard_zero2 k _ K F C12 M) as (Bg & Mg & Fr). exists FE. exact (Sl _ Bg Mg Fr).
 - destruct (lin3v22_root.root_guard_one2 k _ K F C12 M) as (Bg & Mg & Fr). exists FV. exact (Sl _ Bg Mg Fr).
 - exists F1. unfold lawB. cbv zeta. intros U y e Y Lim A. unfold Pnx in Y.
   assert (L2:y+(2*upperP k+3)+1<=limit (2*upperP k+1)) by (unfold limit in *;rewrite Nat.pow_2_r in *;nia).
   destruct (second_bottomB 19 (lin3e93_sweep.p4 (upperP k)) k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) L2 A) as (o & l & e' & Run & Mg & D).
   exists o,l,e',(y+(2*upperP k+3)+3). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
 - exists F1. unfold lawB. cbv zeta. intros U y e Y Lim A.
   destruct (lin3xs6_z_xq3_root.third_bottomB 19 (lin3e93_sweep.p4 (upperP k)) k U y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) ltac:(lia) A) as (o & l & e' & Run & Mg & D).
   exists o,l,e',(y+3*upperP k+7). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
Theorem sweep_first k : 7<=k -> (64<=lin3e83_law.pK k)%Z -> lin3e695_law.rootFirst k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya4_rear0.RootSweep k (rootDate k) (mk2 (rootDate k)).
Proof.
 intros K Pk First Sg. pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 assert (Sd:exists b,lin3e787_seed.seedAt k []=(rootDate k,mk2 (rootDate k),b)).
 { unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k (rootDate k)) as [_|N];[eexists;reflexivity|contradiction]. }
 destruct Sd as (b & Sd). destruct (lin3x04_seed.seed_sweep_pos k [] _ _ b K Lm (or_introl First) Sg Sd) as (A & B & D & E).
 split;[exact A|]. split;[exact B|]. split;[exact D|]. split;[exact E|]. intro Ln.
 destruct (lin3w37_seed.seed_sweep_next k [] _ _ b K Ln (or_introl First) Sg Sd) as (_ & _ & _ & _ & H & _). exact H.
Qed.
