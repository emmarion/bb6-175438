(* lin3xv9_three (lin3xv9, 2026-12-25): THE LADDER PAST AP AT C = 3 mod 4.  The rest of the fee is smaller here (the older word stands behind); rung 0 has room only up to 15 A = 399.9 X.
   rung_low: on every strip S i the LOWERED charge A' has 15 A' <= 382 X (15 A' = 15 A - 160 X (1 - 4^-j), 15 A <= (512 - 40 / 4^j) X), so the room of rung 0 is always there (lin3xv7_three.three_room) and grows with the rung.
   high_read_three, high_walk_three: the reading and the part on every strip past AP, no price window left out. *)
From L3 Require lin3xv7_three lin3xv9_walk lin3xv9_high lin3xu2_seed lin3xu9_mark.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
From L3 Require lin3xv7_root lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
Local Open Scope Z_scope.
Lemma rung_low P i x : (S i<P)%nat -> x mod 4=3 -> onStrip P (S i) x -> 150*lin3e772_index.chargeAt P (lowered P (S i) x)<=3999*scale P.
Proof.
 intros J X3 On. pose proof (lowered_seed P (S i) x) as E. destruct On as [Lo Hi]. rewrite (lin3xu2_seed.raise_last (S i) P ltac:(lia)),Z.add_assoc,<-E in Hi.
 pose proof (lin3xu2_seed.raise_closed (S i) P ltac:(lia)) as R. pose proof (lin3xu9_mark.scale_mono (S P-S i) P ltac:(lia)) as M. pose proof (scale_pos P) as X0. replace (S (P-S i))%nat with (S P-S i)%nat in Hi by lia. rewrite (scaleS P) in R.
 unfold lin3e775_seed.lowStart in *. lia.
Qed.
Local Close Scope Z_scope.
Theorem high_read_three k i y s : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv9_high.highB k i X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Ps On Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv9_high.high_facts k i K Odd J J2 Ps On) as Fa. fold P in Fa.
 destruct (lin3xv7_num.lowered_band P (S i) (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
 { destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
   refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(lia) ltac:(lia) ltac:(exact Nn) ltac:(lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY (rung_low P i _ ltac:(lia) X3 On) Sk St). }
 destruct (lin3xv9_high.high_read 1 9 k i g 1 y s ltac:(lia) K Odd J J2 Ps On Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(lia) ltac:(lia) L M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem high_walk_three n0 z mm i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xv9_high.highR k i FV).
Proof.
 intros k P Kz P64 BigC M J J2 Ps On V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv9_walk.walk_over n0 z mm (lin3xv9_high.highB k i) FV (4*P+13) Kz P64 BigC Odd (proj1 Ps) ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (high_read_three k i y s ltac:(lia) M J J2 Ps On Y Lim Fr).
Qed.
