From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e641_band lin3e641_begin lin3e641_early lin3e641_seed lin3e648_wide lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e684_depth lin3e699_guard lin3e716_iter lin3e764_clock lin3e765_back lin3f27_fold lin3f27_link lin3i04_rows lin3i48_shape lin3i49_rows lin3v05_band lin3v05_front lin3v05_step lin3v06_coarse.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e570_row lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e437_six lin3e504_hist lin3e554_source lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e570_row lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation PL := lin3e38_lvl.PL.
Local Notation amount := lin3e584_plan.amount.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation fourthAge := lin3e653_site.fourthAge.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation aboveRows := lin3i48_shape.aboveRows.
Local Transparent lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e659_bound.wideMarker lin3e653_find.limitAt lin3e765_back.indexAge lin3e764_clock.ordinary lin3e653_site.fourthAge lin3e653_start.horizonY lin3e565_tail.thirdLength lin3e668_law.finalCall.
Definition topAge k z :=
 match z with 0=>fourthAge k | S i=>limitAt (profile k (S i)) (amount k (S i)) (indexAge k i) end.
Lemma limit_le d r m : limitAt d r m<=m.
Proof. unfold lin3e653_find.limitAt. exact (proj1 (lin3e653_find.boundary_spec _ m)). Qed.
Lemma wide_le d r u : lin3e659_bound.wideMarker d r u<=u/2.
Proof. unfold lin3e659_bound.wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ (u/2))). Qed.
Lemma half_sum u m : u<=m -> m/2+u/2<=m.
Proof.
 intro H. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.div_mod_eq u 2).
 revert H0 H1. generalize (m/2),(m mod 2),(u/2),(u mod 2). intros. lia.
Qed.
Lemma third_four x : 4*thirdLength x<=x.
Proof.
 unfold lin3e565_tail.thirdLength. pose proof (Nat.div_mod_eq (x-9) 4) as E.
 revert E. generalize ((x-9)/4),((x-9) mod 4). intros. lia.
Qed.
Lemma row_cap d r u m : u<=m -> rowGrow d r u m<=m/2+(m-u)*(dP d+3)+u/2+3*dP d+10.
Proof.
 intro H. unfold lin3f27_link.rowGrow.
 assert (S:lin3e716_iter.savedCount d r u (u/2) (m-u)<=m/2).
 { unfold lin3e716_iter.savedCount. destruct (m-u) as [|a] eqn:E.
   - apply Nat.Div0.div_le_mono. exact H.
   - refine (Nat.le_trans _ _ _ (wide_le d r (u+a)) _). apply Nat.Div0.div_le_mono. lia. }
 revert S. generalize (lin3e716_iter.savedCount d r u (u/2) (m-u)),((m-u)*(dP d+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma tele_step (t m u W W':nat) : 4*m<=t -> u<=m -> W'<=4*W -> (m-u)*W'+u*W'<=t*W.
Proof.
 intros A B C. rewrite <-Nat.mul_add_distr_r. replace (m-u+u) with m by lia.
 pose proof (Nat.mul_le_mono_l _ _ m C) as X. pose proof (Nat.mul_le_mono_r _ _ W A) as Y.
 rewrite Nat.mul_assoc,(Nat.mul_comm m 4) in X. lia.
Qed.
Lemma row_step d r u m t P :
 u<=m -> 4*m<=t -> dP d+3<=4*(P+3) -> rowGrow d r u m+u*(dP d+3)<=t*(P+3)+m+3*dP d+10.
Proof.
 intros A B C. pose proof (row_cap d r u m A) as R. pose proof (tele_step t m u (P+3) (dP d+3) B A C) as X.
 pose proof (half_sum u m A) as HS.
 revert R X HS. generalize (rowGrow d r u m),((m-u)*(dP d+3)),(u*(dP d+3)),(t*(P+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma index_top k i : indexAge k i=thirdLength (topAge k i).
Proof.
 destruct i as [|j];[reflexivity|].
 unfold topAge,lin3e765_back.indexAge. cbn [lin3e764_clock.ordinary].
 destruct (lin3e764_clock.ordinary k j) as [m s]. reflexivity.
Qed.
Lemma grow_app ws1 : forall ws2,rowsGrow (ws1++ws2)=rowsGrow ws1+rowsGrow ws2.
Proof.
 induction ws1 as [|[[[[d r] u] m] v] ws1 IH];intro ws2;[reflexivity|].
 cbn [List.app lin3f27_fold.rowsGrow]. rewrite IH. lia.
Qed.
Lemma pl_next k j : PL k (S j)=4*PL k j+8.
Proof. change (PL k (S j)) with (Pnx (PL k j)). unfold Pnx. lia. Qed.
Lemma above_tele k z :
 rowsGrow (aboveRows k z)+topAge k z*(PL k (4+z)+3)+4*PL k 4<=
  fourthAge k*(PL k 4+3)+z*(fourthAge k+10)+4*PL k (4+z) /\ topAge k z<=fourthAge k.
Proof.
 induction z as [|i [IH TA]].
 - cbn [lin3i48_shape.aboveRows lin3f27_fold.rowsGrow topAge]. rewrite Nat.add_0_r. split;lia.
 - cbn [lin3i48_shape.aboveRows]. rewrite grow_app. unfold lin3i48_shape.aboveRow. cbv zeta.
   cbn [lin3f27_fold.rowsGrow]. change (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)) with (topAge k (S i)).
   set (u:=topAge k (S i)). set (d:=profile k (S i)). set (r:=amount k (S i)).
   assert (U:u<=indexAge k i) by (apply limit_le).
   pose proof (third_four (topAge k i)) as TF. rewrite <-(index_top k i) in TF.
   assert (DP:dP d=4*PL k (4+i)+8).
   { unfold d. rewrite lin3e684_depth.price_at. replace (4+S i) with (S (4+i)) by lia. apply pl_next. }
   pose proof (row_step d r u (indexAge k i) (topAge k i) (PL k (4+i)) U TF ltac:(lia)) as RS.
   replace (4+S i) with (S (4+i)) by lia. rewrite (pl_next k (4+i)). rewrite DP in RS.
   split;[|lia].
   assert (E:S i*(fourthAge k+10)=i*(fourthAge k+10)+fourthAge k+10) by lia. rewrite E.
   revert IH RS U TF TA.
   generalize (rowsGrow (aboveRows k i)). generalize (rowGrow d r u (indexAge k i)).
   generalize (topAge k i*(PL k (4+i)+3)). generalize (u*(4*PL k (4+i)+8+3)).
   generalize (fourthAge k*(PL k 4+3)). generalize (i*(fourthAge k+10)).
   intros. lia.
Qed.
Lemma close_arith g1 g2 g3 g4 gA R CW XW YW UW TW hq hc C q X Y u4 m2 m3 m4 P1 P2 P3 P4 A T F p z :
 g1<=hq+R+hc+3*P1+10 -> g2+XW<=CW+m2+3*P2+10 -> g3+YW<=XW+m3+3*P3+10 -> g4+UW<=YW+m4+3*P4+10 ->
 gA+TW+4*P4<=UW+z*(u4+10)+4*A ->
 hq<=q+1 -> hc<=C -> P2=4*P1+8 -> P3=4*P2+8 -> P4=4*P3+8 -> T=4*A+8 -> P1=8*p+16 ->
 4*m2<=C -> 4*m3<=X -> X<=m2 -> 4*m4<=Y -> Y<=m3 -> u4<=m4 ->
 CW=C*(P1+3) -> 26*(A+3)<=TW -> F*(2*p+2)<=T -> 100*C<=332*F -> 1000*q<=3412*F ->
 368*F=3*p+11 -> 1024*(z+1)<=F ->
 g1+(g2+(g3+(g4+gA)))<=R+8*T.
Proof.
 intros H1 H2 H3 H4 HA Hq Hc E2 E3 E4 ET E1 M2 M3 XM M4 YM UM EC TT FT CF QF PF ZF.
 subst CW P2 P3 P4 T P1.
 assert (UC:u4<=C) by lia.
 pose proof (Nat.mul_le_mono_r _ _ (8*p+16+3) CF) as N1.
 pose proof (Nat.mul_le_mono_l _ _ z UC) as N2.
 pose proof (Nat.mul_le_mono_l _ _ z CF) as N3.
 assert (PZ:8*z+200<=p) by lia.
 pose proof (Nat.mul_le_mono_l _ _ F PZ) as N4.
 lia.
Qed.
Lemma dp_third k : dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))=PL k 3.
Proof. reflexivity. Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.
Theorem grow_top n z :
 level n=z+7 -> 26<=topAge (level n) z -> lin3v05_step.growCap n z.
Proof.
 intros K TOP. unfold lin3v05_step.growCap. cbv zeta.
 destruct (lin3v06_coarse.coarse_root n z K) as [_ R2]. destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & _).
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _ & QH). cbv zeta in R2,Cq,CH,QH.
 set (k:=level n) in *. assert (K7:7<=k) by lia.
 destruct (lin3v05_band.top_facts k z K) as (HF & _ & L2 & _). cbv zeta in HF,L2.
 pose proof (pow_lin z) as PZ.
 destruct (lin3e668_law.final_bounds k (rootDate k) K7 (lin3e671_law.root_date k K7)) as [XF _].
 destruct (above_tele k z) as [AT TA].
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *.
 assert (E1:dP (lowD k 3)=8*P0K k+16) by (change (dP (lowD k 3)) with (Pnx (PK k));unfold Pnx,PK;lia).
 assert (E2:dP (lin3e437_six.secondD k)=4*dP (lowD k 3)+8).
 { rewrite lin3i49_rows.dp2. change (dP (lowD k 3)) with (Pnx (PK k)). change (upperP k) with (Pnx (PK k)). unfold Pnx. lia. }
 assert (E3:PL k 3=4*dP (lin3e437_six.secondD k)+8).
 { rewrite lin3i49_rows.dp2. change (PL k 3) with (Pnx (Pnx (upperP k))). generalize (upperP k). intro w. unfold Pnx. lia. }
 assert (E4:PL k 4=4*PL k 3+8) by (apply pl_next).
 assert (ET:dP (profile k (S z))=4*PL k (4+z)+8).
 { rewrite lin3e684_depth.price_at. replace (4+S z) with (S (4+z)) by lia. apply pl_next. }
 assert (C12:4*S (finalCall C)<=C).
 { unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as E.
   revert E. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 pose proof (row_cap (lowD k 3) (lin3e504_hist.due k 0) C (S (S q)) ltac:(lia)) as H1.
 pose proof (row_step (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k) (S (finalCall C)) C
   (dP (lowD k 3)) ltac:(lia) C12 ltac:(lia)) as H2.
 pose proof (row_step (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0))
   (horizonY k) (thirdLength (horizonX k)) (horizonX k) (dP (lin3e437_six.secondD k))
   (limit_le _ _ _) (third_four _) ltac:(rewrite dp_third;lia)) as H3.
 pose proof (row_step (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k)) (horizonY k) (PL k 3)
   (limit_le _ _ _) (third_four _) ltac:(change (dP (profile k 0)) with (PL k 4);lia)) as H4.
 rewrite dp_third in H3. change (dP (profile k 0)) with (PL k 4) in H4.
 pose proof (third_four (horizonX k)) as M3. pose proof (third_four (horizonY k)) as M4.
 assert (YM:horizonY k<=thirdLength (horizonX k)) by (apply limit_le).
 assert (UM:fourthAge k<=thirdLength (horizonY k)) by (apply limit_le).
 assert (TT:26*(PL k (4+z)+3)<=topAge k z*(PL k (4+z)+3)) by (apply Nat.mul_le_mono_r;exact TOP).
 unfold lin3i48_shape.rootRow,lin3i48_shape.rowsOf,lin3i48_shape.secondRow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow.
 cbv zeta. cbn [lin3f27_fold.rowsGrow]. fold C q.
 assert (HQ:S (S q)/2<=q+1).
 { pose proof (Nat.div_mod_eq (S (S q)) 2) as E. revert E. generalize (S (S q)/2),(S (S q) mod 2). intros. lia. }
 assert (HC:C/2<=C) by (apply Nat.Div0.div_le_upper_bound;lia).
 exact (close_arith _ _ _ _ _ _ _ _ _ _ _ _ _ C q (horizonX k) (horizonY k) (fourthAge k)
   (S (finalCall C)) (thirdLength (horizonX k)) (thirdLength (horizonY k))
   (dP (lowD k 3)) (dP (lin3e437_six.secondD k)) (PL k 3) (PL k 4) (PL k (4+z)) (dP (profile k (S z))) (4^(5+z)) (P0K k) z
   H1 H2 H3 H4 AT HQ HC E2 E3 E4 ET E1 C12 M3 ltac:(lia) M4 YM UM eq_refl TT L2 CH QH HF PZ).
Qed.
Local Notation bound_age := lin3e641_seed.bound_age.
Lemma boundary_mono ok m : lin3e653_find.boundary_at ok m<=lin3e653_find.boundary_at ok (S m).
Proof. cbn [lin3e653_find.boundary_at]. destruct (ok (lin3e653_find.boundary_at ok m));lia. Qed.
Lemma limit_mono d r m m' : m'<=m -> limitAt d r m'<=limitAt d r m.
Proof.
 intro H. induction H as [|m H IH];[apply le_n|].
 refine (Nat.le_trans _ _ _ IH _). unfold lin3e653_find.limitAt. apply boundary_mono.
Qed.
Lemma limit_floor d r m h :
 S h<=m -> (forall u,u<=h -> (lin3e570_row.rowPrice d r u<=dM d)%Z) -> S h<=limitAt d r m.
Proof.
 intros M Safe. rewrite <-(lin3i04_rows.pin_deadline d r (S h) h (le_n _) Safe) at 1.
 exact (limit_mono d r m (S h) M).
Qed.
Theorem fourth_floor k z : k=z+7 -> S (bound_age (S z))<=fourthAge k.
Proof.
 intro K. assert (K7:7<=k) by lia.
 pose proof (lin3e653_start.computed_second k K7) as X. pose proof (lin3e653_start.computed_third k K7) as Y.
 destruct (lin3e641_early.third_room k z _ _ K X Y) as [_ M].
 unfold lin3e653_site.fourthAge. apply (limit_floor _ _ _ _ M). intros u U.
 exact (lin3e641_band.credit_high k 3 _ _ (S z) u ltac:(lia) (lin3e641_begin.fourth_credit k z K)
   (proj1 (lin3e648_wide.profiles k 0 K7 ltac:(lia))) eq_refl U).
Qed.
Theorem age_floor k z j : k=z+7 -> j<=z -> S (bound_age (S z-j))<=topAge k j.
Proof.
 intros K J. induction j as [|i IH].
 - rewrite Nat.sub_0_r. exact (fourth_floor k z K).
 - specialize (IH ltac:(lia)). replace (S z-i) with (S (z-i)) in IH by lia.
   apply lin3e641_early.room_next in IH. rewrite <-(index_top k i) in IH.
   replace (S z-S i) with (z-i) by lia.
   change (topAge k (S i)) with (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)).
   rewrite <-(lin3i04_rows.pin_credit k (S i) (z-i) (S (bound_age (z-i))) ltac:(lia) ltac:(lia) (le_n _)) at 1.
   exact (limit_mono _ _ _ _ IH).
Qed.
Theorem top_age k z : k=z+7 -> 49<=topAge k z.
Proof.
 intro K. pose proof (age_floor k z z K (le_n _)) as H.
 replace (S z-z) with 1 in H by lia. exact H.
Qed.
Theorem grow_all n z : level n=z+7 -> lin3v05_step.growCap n z.
Proof.
 intro K. apply (grow_top n z K). pose proof (top_age (level n) z K). lia.
Qed.
Theorem coarse_all n z : level n=z+7 -> lin3v05_front.coarseW n z.
Proof. intro K. exact (lin3v06_coarse.coarse_grow n z K (grow_all n z K)). Qed.
