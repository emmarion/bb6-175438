From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e35_kap lin3e38_lvl lin3e395_band lin3e41_tow lin3e56_memo lin3e584_plan lin3e584_row lin3e626_kind lin3e681_scale lin3e684_depth lin3e687_row lin3e714_train lin3e72_ind lin3e761_width lin3e769_width lin3e93_sweep lin3i08_kind lin3i18_cap lin3i22_rear lin3i25_sizes lin3v05_band lin3v05_end lin3v11_loose lin3v14_face.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Lemma rowp_pl k J : lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J=lin3e38_lvl.PL k (2+J).
Proof. induction J as [|J IH];[reflexivity|]. replace (2+S J) with (S (2+J)) by lia. change (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) (S J)) with (Pnx (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J)). rewrite IH. reflexivity. Qed.
Lemma top_is_row k z : k=z+7 ->
 dP (profile k (S z))=lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP k)) (k-4).
Proof.
 intro K. rewrite lin3e684_depth.price_at.
 change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2). rewrite rowp_pl. f_equal. lia.
Qed.
Definition handWin n (v:nat) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in
 4*T+4*z+78<=4*v+2*P0K ka /\ 4*v+2*P0K ka<=8*T+4*z+2.
Local Transparent lin3e223_place.upperP.
Lemma virtual_index n z v :
 let ka:=level n in let T:=dP (profile ka (S z)) in let A1:=altitude ka (S z) in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> handWin n v ->
 dbAt ka z+19<=2+v+f-A1 /\ 2+v+f-A1+4<=A1 /\ A1<=2+v+f.
Proof.
 intros ka T A1 e C f K (H1 & H2). cbv zeta in H1,H2. fold ka in H1,H2.
 replace (ka-7) with z in H1,H2 by lia. fold T in H1,H2.
 pose proof (lin3v05_band.alt_closed ka z) as HA. fold T A1 in HA.
 pose proof (lin3v05_band.db_closed ka z) as HD. fold T in HD.
 pose proof (proj2 (lin3i25_sizes.level_far n (ka-4))) as HF. cbv zeta in HF. fold ka e C f in HF.
 pose proof (lin3i25_sizes.rowP_closed C (ka-4)) as HR.
 pose proof (top_is_row ka z K) as HT. fold T C in HT. rewrite <-HT in HR.
 pose proof (lin3i25_sizes.exit_gap n) as HE. fold ka e C in HE.
 assert (HC:C=32*P0K ka+72) by (unfold C,lin3e223_place.upperP,Pnx,PK;lia).
 assert (HJ:ka-4=z+3) by lia. rewrite HJ in HF,HR.
 revert H1 H2 HA HD HF HR HE HC.
 generalize (4^(z+3)*(3*C+8)),(dbAt ka z),(P0K ka). clearbody T A1 e C f. clear. intros W D0 p0. intros. lia.
Qed.
Theorem line_sizes n z v s p (R:list run) q' :
 let ka:=level n in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 handWin n v -> 2*T<=q'<=16*T ->
 Cc+(2+v+f)<=p<=Cc+(2+v+f)+2 -> lin3e626_kind.suffix s p=den R 0inf ->
 (forall one,s<>lin3e626_kind.Swept one) ->
 64<=q' /\ T+40<=q'+5 /\ q'+5+3*T+12<=lin3e714_train.limit T /\
 lin3v11_loose.looseRoomG (13+Z.of_nat z+2) Cc (q'+5+3*T+9) /\
 match s with
 | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) (jxOf n) (S z) false (PEof Cc) (q'+5+3*T+9+Cc+3) p
 | _ => lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3)
 end.
Proof.
 intros ka T Cc e C f K Z1 Zc HW Q Pw Sf NS.
 destruct (lin3v14_face.top_any n z q' K Zc Q) as (A1 & A2 & A3 & A4).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
 destruct (virtual_index n z v K HW) as (Lo & Hi & Ge). fold ka T e C f in Lo,Hi,Ge.
 set (u:=2+v+f-altitude ka (S z)) in *.
 assert (Pw2:u+altitude ka (S z)+Cc<=p<=u+altitude ka (S z)+Cc+4) by (unfold u;clear - Pw Ge;lia).
 destruct s as [one| | |].
 - exfalso. exact (NS one eq_refl).
 - exact (lin3v05_end.end_train n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_plain n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_ice n z q' u p K Z1 Q Lo Hi Pw2).
Qed.
Theorem cap_line n i (fb:N) : 3<=n -> Nat.even (S n)=true ->
 (lin3e395_band.initial_width (S n) fb<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Proof.
 intros H He.
 refine (Z.le_trans _ _ _ (lin3e761_width.odd_width (S n) _ He) _).
 rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 pose proof (lin3i18_cap.alt_low (lin3e221_loop.level (S n)) i) as A.
 pose proof (lin3i18_cap.limit_low (lin3e221_loop.level (S n)) i false) as L.
 pose proof (lin3e681_scale.scale_large (lin3e221_loop.level (S n)) ltac:(unfold lin3e221_loop.level;lia)) as G.
 replace (lin3e221_loop.level (S n)) with (S n+4) in * by (unfold lin3e221_loop.level;lia).
 revert S1 A L G. generalize (lin3e35_kap.P0K (S n+4)) (lin3e56_memo.lp (lin3e72_ind.seqL (S n)))
   (lin3e584_plan.altitude (S n+4) i) (lin3e769_width.upperLimit (S n+4) i false). intros. lia.
Qed.
