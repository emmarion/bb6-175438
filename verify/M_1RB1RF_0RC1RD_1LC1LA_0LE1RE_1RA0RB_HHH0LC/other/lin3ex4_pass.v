From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation lastPassO := lin3x05_pass.lastPassO.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation uT := lin3v08_fold.uT.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Definition both n M fr qe : Prop := lastPass n M fr qe /\ lastPassO n M fr qe.
Definition readR n mode (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear (c:Q*tape),tailSite n q rear mode c ->
  exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid.
Theorem site_roomO n U c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 7<=k -> lin3v09_site.roomGuard n q mode -> occSite n U c ->
 exists dst,c -[tm]->* dst /\ tailSite n q (occRear k U) mode dst.
Proof.
 intros k q mode K Guard (_ & Test & Site).
 exact (lin3v09_site.selected_tail_room n q _ mode c (lin3e700_space.room_to_cross n K)
   (lin3f01_site.last_room n K) Test Guard Site).
Qed.
Theorem read_both n mode M fr qe : let k:=level n in let q:=lastTurn k in
 7<=k -> lin3e787_stop.chooseStop k q=mode -> lin3v09_site.roomGuard n q mode -> readR n mode M fr qe -> both n M fr qe.
Proof.
 intros k q K Stop Rg Rd. split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c Site.
   pose proof (lin3v21_four.site_tail_room n U c K) as ST. cbv zeta in ST. fold k q in ST. rewrite Stop in ST.
   destruct (ST Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
   pose proof (site_roomO n U c K) as ST. cbv zeta in ST. fold k q in ST. rewrite Stop in ST.
   destruct (ST Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Local Transparent upperP.
Theorem occ_pinch_band_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=negb (Nat.even u) in
 k mod 4=2 -> 7<=k -> lin3v04_band.fullBand k q -> 4<=u -> occSite n U src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) (occRear k U))) dst.
Proof.
 intros m k q d u b K4 K7 B U4 Site.
 destruct (lin3x05_merge.occ_merge_band n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (lin3v14_pinchs.pinch_full_exit n q _ mid K4 K7 eq_refl B Test (lin3e700_space.room_to_cross n K7) Cnt U4 X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.
Theorem occ_pinch_two_reading n U (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3v04_band.fullBand k q -> 4<=uT n -> occSite n U src ->
 lin3v14_twin.qeMP n+j+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uT n)=false -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n+j)) (den (occRear k U)) dst.
Proof.
 cbv zeta. intros K4 K7 B U4 Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v14_twin.frMP,lin3v14_twin.qeMP,lin3v08_fold.uT in *. cbv zeta in *.
 pose proof (occ_pinch_band_pass n U src) as X. cbv zeta in X.
 destruct (X K4 K7 B U4 Site) as (mid & Run & At). clear X.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 rewrite <-Len in Lim,Pos|-*.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));cbn [negb];intros At Lim Pos.
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in Pos;lia|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
   unfold lin3v04_pass.mergedR in At.
   assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
   unfold S0 in Pa2.
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
     match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
   exact Pa2.
Qed.
Local Opaque upperP.
Definition sizeP n z (M:Z) (fr:lin3f27_link.front) (qe h:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 fr<>FV /\ 18+4*q<=h<=18+4*q+4 /\
 (PK k+3+u*(PK k+3)<=qe /\ qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20) /\
 (uT n<=u+2 /\ u<=uT n+2) /\
 (u*(PK k+3)+2*q+7<=qe /\ qe<=u*(PK k+3)+2*q+16*(PK k+3)+40) /\
 lin3v14_face.capF n (S z) M.
Lemma sweep_le n : 4<=n -> lin3e456_mar.sweep_size (S n)<=12*PK (level n)+63.
Proof.
 intro N4. pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;clear;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC. cbv zeta.
 revert S1 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))). clear. intros. lia.
Qed.
Definition stopR (k:nat) (s:lin3y03_num.stopKind) : bool :=
 if Nat.eqb (k mod 4) 2 then match s with lin3y03_num.One | lin3y03_num.Two | lin3y03_num.Three | lin3y03_num.ThreeLean | lin3y03_num.Four | lin3y03_num.Full => true | _ => false end
 else if Nat.eqb (k mod 4) 3 then match s with lin3y03_num.One | lin3y03_num.Two | lin3y03_num.Three | lin3y03_num.Four | lin3y03_num.FourLean | lin3y03_num.Short | lin3y03_num.Full => true | _ => false end
 else false.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Lemma size_of n z M fr qe x (A B:nat) : let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) (18+4*q+x) in
 x<=3 -> fr<>FV -> qe=A+u*(PK k+3)+2*q+B -> PK k+4<=A -> 7<=A+B ->
 A+B<=lin3e456_mar.sweep_size (S n)+4*PK k+31 -> A+B<=16*PK k+88 -> lin3v14_face.capF n (S z) M -> sizeP n z M fr qe (18+4*q+x).
Proof.
 intros k q u X Nf E A1 A2 A3 A4 Cap. unfold sizeP. cbv zeta. fold k q u.
 destruct (lin3v16_four.turns_any n x X) as (V1 & V2). cbv zeta in V1,V2. fold k q u in V1,V2.
 split;[exact Nf|]. split;[clear - X;lia|]. rewrite E. generalize dependent (u*(PK k+3)). clear - A1 A2 A3 A4 V1 V2 Cap. intros.
 split;[lia|]. split;[lia|]. split;[lia|exact Cap].
Qed.
Lemma cap_pinch n0 z : let n:=S n0 in level n mod 4=2 -> 4<=n -> lin3v14_face.capF n (S z) (mP n).
Proof.
 intros n K4 N4. apply (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia)). apply lin3v05_step.odd_two.
 replace (n+4) with (level n) by (unfold level;lia). exact K4.
Qed.
Lemma cap_fold n0 z : let n:=S n0 in level n mod 4=3 -> 4<=n -> lin3v14_face.capF n (S z) (mF n).
Proof.
 intros n K4 N4. change (lin3v08_fold.capT n (S z)). apply lin3v08_size.cap_step_two;[clear - N4;lia|].
 apply Nat.even_spec. unfold n,level in K4. exists (2*((S (S (S n0))+2)/4)).
 pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. unfold n. lia.
Qed.
Theorem stop_pass n0 z s : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (64<=pK k)%Z -> stopR k s=true -> lin3y03_num.stopP k s ->
 exists M fr qe h,both n M fr qe /\ sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 R SP. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3w48_c_w24_fold.turns_four3 n z Kz) as U4.
 pose proof (lin3w48_c_w23_pinch1.one_turns n z Kz) as U1.
 assert (Room:forall M fr qe h,sizeP n z M fr qe h -> qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { intros M fr qe h (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z qe h Kz Hh W1 W2)))). }
 assert (Rg:forall mode,lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode -> lin3v09_site.roomGuard n q mode).
 { intros mode St Ar. apply lin3v09_site.guard_room. pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite St in Tg. exact (Tg Ar). }
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 unfold stopR in R. destruct (Nat.eqb (k mod 4) 2) eqn:M2;[apply Nat.eqb_eq in M2|destruct (Nat.eqb (k mod 4) 3) eqn:M3;[apply Nat.eqb_eq in M3|discriminate R]].
 - pose proof (cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
   destruct s;try discriminate R;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) (lin3v16_modes.frOneP n) (lin3v16_modes.qeOneP n) (18+4*q+0)).
     { apply (size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|unfold lin3v16_modes.frOneP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_modes.one_reading_pinch n rear c M2 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
     { apply (size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     do 4 eexists. split;[|exact Sz]. pose proof (lin3w48_c_w20_pinch30.trail_two n z Kz St Ar) as Tr.
     destruct (lin3w48_c_w16_fold.stop_facts n z Kz St Ar) as (Tg & _).
     split;[exact (lin3v15_last.last_crossTwo_pinch n M2 K St Tg Tr)|exact (lin3x05_last.occ_crossTwo_pinch n M2 K St Tg Tr)].
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|unfold lin3v14_twin.frMP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_cthree.three_reading_pinch n rear c M2 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & E1 & E2). fold q in St,E1,E2.
     assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v21_cthree.qeTL n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) 8);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v21_cthree.qeTL;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     pose proof (lin3w26_lean.lean_three n K St E1 E2) as Lb.
     apply (read_both n lin3e787_stop.CrossThree _ _ _ K St (proj1 Lb)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v21_cthree.three_reading_pinch_lean n rear c M2 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
     { apply (size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v16_four.four_reading_pinch n rear c M2 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (B & _). cbn [lin3v08_fold.bandT] in B.
     assert (Sz:sizeP n z (mP n) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|unfold lin3v14_twin.frMP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz]. split.
     * exact (lin3v15_last.last_mergeTwo_pinch n z Kz M2 B ltac:(clear - Rm;fold k q;lia) (fun _=>Lq)).
     * unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
       exact (occ_pinch_two_reading n U c M2 K B U2 Site ltac:(clear - Rm;fold k q;lia) (fun _=>Lq)).
 - pose proof (cap_fold n0 z M3 N4) as Cap. fold n in Cap.
   destruct s;try discriminate R;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) (lin3v16_modes.frOneF n) (lin3v16_modes.qeOneF n) (18+4*q+0)).
     { apply (size_of n z _ _ _ 0 (PK k+4) 7);[clear;lia|unfold lin3v16_modes.frOneF;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_modes.one_reading_fold n rear c M3 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
     { apply (size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     destruct (lin3w48_c_w16_fold.stop_facts n z Kz St Ar) as (Tg & Ro & Cnt & Gt & En & Nen & U4' & _).
     split;[exact (lin3v15_last.last_crossTwo_fold n M3 K St Tg Ro Cnt Ar Gt En Nen U4' Rm (fun _=>Lq))|exact (lin3x05_last.occ_crossTwo_fold n M3 K St Tg Ro Cnt Ar Gt En Nen U4' Rm (fun _=>Lq))].
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|unfold lin3v08_fold.frT;destruct (_ && _)%bool;discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_cthree.three_reading_fold n rear c M3 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
     { apply (size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_both n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v16_four.four_reading_fold n rear c M3 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (St & Ed). fold q in St,Ed.
     assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
     { apply (size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     pose proof (lin3w24_room.lean_room n K St Ed) as Lr.
     apply (read_both n lin3e787_stop.CrossFour _ _ _ K St (lin3v21_four.room_of_lean n K Lr)). unfold readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v21_four.four_reading_fold_lean n rear c M3 K St Lr U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + assert (Sz:sizeP n z (mF n) (lin3v08_fold.frT n false) (lin3v08_fold.qeT n false) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     split;[exact (lin3v15_last.last_mergeTwo_fold n false M3 K SP ltac:(clear - Rm;fold k q;lia) Lq)|exact (lin3x05_merge.occ_mergeTwo_fold n false M3 K SP ltac:(clear - Rm;fold k q;lia) Lq)].
   + destruct SP as (B & _).
     assert (Sz:sizeP n z (mF n) (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|unfold lin3v08_fold.frT;destruct (_ && _)%bool;discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     split;[exact (lin3v15_last.last_mergeTwo_fold n true M3 K B ltac:(clear - Rm;fold k q;lia) Lq)|exact (lin3x05_merge.occ_mergeTwo_fold n true M3 K B ltac:(clear - Rm;fold k q;lia) Lq)].
Qed.
