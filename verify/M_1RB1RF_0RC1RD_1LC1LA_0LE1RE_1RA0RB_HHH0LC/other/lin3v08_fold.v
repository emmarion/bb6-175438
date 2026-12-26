From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e395_band lin3e504_hist lin3e659_bound lin3e699_guard lin3e705_end lin3e707_token lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e769_width lin3e787_site lin3e787_visit lin3e91_chain lin3e93_sweep lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_root lin3i44_pass lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v08_exit lin3v08_full.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap lin3e705_end lin3e787_site lin3e91_chain lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation foldW := lin3e395_band.initial_width.
Definition bandT k q (full:bool) : Prop :=
 if full then lin3v04_band.fullBand k q else lin3v04_band.shortBand k q.
Definition uT n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+2).
Definition frT n (full:bool) : lin3f27_link.front :=
 if (full && Nat.even (uT n))%bool then lin3f27_link.FE else lin3f27_link.F1.
Definition qeT n (full:bool) : nat :=
 let k:=level n in let q:=lastTurn k in let u:=uT n in let d:=3+2*(q+2) in
 if full then (if Nat.even u then 3*PK k+10+u*(PK k+3)+d else 3*PK k+10+u*(PK k+3)+S d)
 else lin3v08_exit.shortSize k u d.
Definition capT n i : Prop :=
 (foldW (S n) (Fb1R (S n))<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Local Transparent upperP.
Lemma k1_gaps n q0 (R:list run) (src:Q*tape) :
 let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 7<=k -> 64<=q0 -> q0+j<=lin3e714_train.limit (upperP k) ->
 lin3i44_pass.enteredM (foldW (S n) (Fb1R (S n))) (S n) true q0 3 (trailRuns (previousGaps k q) R) src ->
 exists dst,src -[tm]->* dst /\
  lin3i03_meter.metAt (foldW (S n) (Fb1R (S n))) (S n)
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (q0+j)) (den R) dst.
Proof.
 cbv zeta. intros K7 Q Lim En.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 rewrite <-Len in Lim.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true q0 3 _ R src P0 Tg Q Lim (or_introl eq_refl) En)
   as (dst & Run & At).
 rewrite Len in At. exists dst. split;[exact Run|]. exact At.
Qed.
Ltac sizeOf At k :=
 match type of At with lin3i03_meter.metAt _ _ (lin3e714_reserve.margin _ _ _ _ ?a _) _ _ => k a end.
Theorem two_reading n U (full:bool) (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> bandT k q full -> siteAt n U src ->
 qeT n full+j+1<=lin3e714_train.limit (upperP k) ->
 (frT n full=lin3f27_link.FE -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (foldW m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frT n full) (qeT n full+j)) (den (lastRear k U)) dst.
Proof.
 cbv zeta. intros K4 K7 B Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold frT,qeT,uT in *. cbv zeta in *.
 destruct full;cbn [bandT andb] in *.
 - pose proof (lin3v08_full.full_band_pass n U src) as X. cbv zeta in X.
   destruct (X K4 K7 B Site) as (mid & Run & At). clear X.
   revert At Lim Pos.
   destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));intros At Lim Pos.
   +
     specialize (Pos eq_refl).
     destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
     assert (P0:128<=upperP (S (S n)+2)).
     { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
     change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
     rewrite <-Len in Lim,Pos|-*.
     destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in Pos;lia|].
     inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
     unfold lin3v04_pass.mergedR in At.
     sizeOf At ltac:(fun a=>pose (S0:=a)).
     assert (Q64:64<=S0) by (unfold S0,PK;lia).
     assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
     assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
     destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
     destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
     unfold S0 in Pa2.
     exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
     match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
       match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
     exact Pa2.
   + unfold lin3v04_pass.mergedR in At.
     sizeOf At ltac:(fun a=>pose (S0:=a)).
     assert (Q64:64<=S0) by (unfold S0,PK;lia).
     destruct (k1_gaps n S0 _ mid K7 Q64 ltac:(unfold S0;lia) At) as (dst & R1 & At1). unfold S0 in At1.
     exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - pose proof (lin3v08_exit.short_band_pass n U src) as X. cbv zeta in X.
   destruct (X K4 K7 B Site) as (mid & Run & At). clear X.
   assert (Q:64<=lin3v08_exit.shortSize (level n) (turnsLeft (S n) (18+4*lastTurn (level n)+2))
     (3+2*(lastTurn (level n)+2))).
   { unfold lin3v08_exit.shortSize. destruct (Nat.even _);unfold PK;lia. }
   destruct (k1_gaps n _ _ mid K7 Q ltac:(clear - Lim;lia) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
