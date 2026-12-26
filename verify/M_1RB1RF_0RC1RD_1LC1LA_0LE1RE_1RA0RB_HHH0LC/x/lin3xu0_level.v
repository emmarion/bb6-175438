(* lin3xu0_level (stage lin3xu0, ROWGEN): THE ROWS PART OF A LEVEL FROM ONE LIST OF ROW STATES, row two first.
   rows_ok    : the rows are a link to the front F1 and small enough (RowsOK of lin3xs4_product), any states, any mix; b0 = true: the root is occupied at C = 3 mod 4, row two has one more visit
   head_law   : what row two leaves (SecondLaw), states Paid, Tall, Odd, Spent
   tail_arr   : what the entry leaves from row three up (TailLaw): arrT us = quiet above row three, row three any state (Carry only below a paid row four)
   zero_arr   : row two Carry (EntryOK), row three paid, the rest quiet
   Each is used by lin3xu0_reg as one factor of the product. *)
From L3 Require lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_cancel lin3xu0_arrive lin3xe2_rows lin3xs4_parts lin3xs4_rows lin3xs4_roots lin3xt0_tall lin3xt0_rows lin3xe2_num lin3xe2_row lin3x05_pass lin3x05_guard lin3xi2_visit lin3e786_test lin3exv_dates lin3e767_fund lin3e767_walk lin3e767_resume lin3w36_row lin3e288_reserve lin3e729_slots lin3e774_residue lin3e774_inside lin3e772_index lin3e647_price lin3e653_find lin3e584_plan lin3e566_law lin3f10_guard.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_fin lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e729_inner lin3e756_wide lin3e766_view lin3e768_choose lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e83_law lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3i49_rows lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3x05_pass lin3xb7_link lin3xe2_rows lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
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
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
From L3 Require Import lin3xu0_state.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation quiet := lin3xu0_arrive.quiet.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt.
(* ---- SIZES.  oldV: the row before any law, paid and unraised (the rows of lin3i48_shape.rowsOf). *)
Definition oldV k j : rowD := (rD k j,rR k j,rU k j,rM k j,lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j)).
Definition cost k j (b:bool) : nat := if b then dP (rD k j)+3+rM k j else 0.
Lemma saved_next d r u h t : savedCount d r u h (S t)=wideMarker d r (u+t). Proof. reflexivity. Qed.
Lemma raise_grow d r x m : x<=m -> rowGrow d r x (S m)<=rowGrow d r x m+(dP d+3+m).
Proof.
 intro L. unfold lin3f27_link.rowGrow. replace (S m-x) with (S (m-x)) by lia. rewrite saved_next,Nat.mul_succ_l. replace (x+(m-x)) with m by lia.
 pose proof (lin3w11_size.wide_half d r m). pose proof (Nat.Div0.div_le_upper_bound m 2 m ltac:(lia)). lia.
Qed.
Lemma step_grow d r x m : S x<m -> rowGrow d r (S x) m<=rowGrow d r x m.
Proof.
 intro L. unfold lin3f27_link.rowGrow. replace (m-S x) with (S (m-S (S x))) by lia. replace (m-x) with (S (S (m-S (S x)))) by lia. rewrite !saved_next.
 replace (S x+(m-S (S x))) with (x+S (m-S (S x))) by lia. rewrite (Nat.mul_succ_l (S (m-S (S x)))).
 pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia.
Qed.
Lemma grow_one d r u m (v:lin3e257_budget.fields) : rowsGrow (cons (d,r,u,m,v) nil)=rowGrow d r u m. Proof. cbn [lin3f27_fold.rowsGrow]. apply Nat.add_0_r. Qed.
Lemma unpaid_grow d r x m (b:bool) : S x<m -> rowGrow d r (S x) (if b then S m else m)<=rowGrow d r x m+(if b then dP d+3+m else 0).
Proof.
 intro J. destruct b.
 - exact (Nat.le_trans _ _ _ (step_grow d r x (S m) ltac:(lia)) (raise_grow d r x m ltac:(lia))).
 - rewrite Nat.add_0_r. exact (step_grow d r x m J).
Qed.
Lemma rowV_grow k j b st : 7<=k -> Fact k j st -> rowsGrow [rowV k j b st]<=rowsGrow [oldV k j]+cost k j b.
Proof.
 intros K F. unfold rowV,oldV,lin3xe2_row.lowOf,lim,cost. cbv zeta.
 destruct (lin3xu0_row.date_stop k j K) as (Le & _).
 destruct st;cbn [Fact] in F;cbv zeta in F;rewrite !grow_one.
 1,2,3:destruct b;[exact (raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n].
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj2 F)))).
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj1 F)))).
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj1 F)))).
Qed.
Fixpoint costs k j b (us:list (Z*rstate)) : nat := match us with nil => 0 | (_,st)::us' => cost k j b+costs k (S j) (isCarry st) us' end.
Theorem rowsV_grow k us : 7<=k -> forall j b,Facts k j us -> rowsGrow (rowsV k j b us)<=rowsGrow (List.map (oldV k) (List.seq j (length us)))+costs k j b us.
Proof.
 intro K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [Facts] in F. destruct F as (F0 & _ & _ & F).
 cbn [rowsV length List.seq List.map costs]. pose proof (rowV_grow k j b st K F0) as A. pose proof (IH (S j) (isCarry st) F) as B.
 change (rowV k j b st::rowsV k (S j) (isCarry st) us) with ([rowV k j b st]++rowsV k (S j) (isCarry st) us).
 change (oldV k j::List.map (oldV k) (List.seq (S j) (length us))) with ([oldV k j]++List.map (oldV k) (List.seq (S j) (length us))).
 rewrite !lin3xe2_rows.grow_app. lia.
Qed.
Lemma old_0 k : oldV k 0=lin3i48_shape.secondRow k. Proof. reflexivity. Qed.
Lemma old_1 k : 7<=k -> oldV k 1=lin3i48_shape.thirdRow k. Proof. intro K. unfold lin3i48_shape.thirdRow. cbv zeta. rewrite (lin3i49_final.third_base k K). reflexivity. Qed.
Lemma old_2 k : oldV k 2=lin3i48_shape.fourthRow k. Proof. reflexivity. Qed.
Lemma old_3 k i : oldV k (3+i)=lin3i48_shape.aboveRow k i.
Proof. unfold oldV. change (3+i) with (S (S (S i))). rewrite (lin3xu0_row.up_date k (S i)),(lin3xu0_row.up_dead k (S i)). reflexivity. Qed.
Lemma old_above k z : lin3i48_shape.aboveRows k z=List.map (oldV k) (List.seq 3 z).
Proof.
 induction z as [|z IH];[reflexivity|]. change (lin3i48_shape.aboveRows k (S z)) with (lin3i48_shape.aboveRows k z++[lin3i48_shape.aboveRow k z]).
 rewrite List.seq_S,List.map_app,IH,<-old_3. reflexivity.
Qed.
Lemma old_rows k z : 7<=k -> lin3i48_shape.rowsOf k z=List.map (oldV k) (List.seq 0 (3+z)).
Proof.
 intro K. unfold lin3i48_shape.rowsOf. rewrite <-old_0,<-(old_1 k K),<-old_2,old_above. generalize (oldV k). intro g. reflexivity.
Qed.
Lemma costs_quiet k us : forall j,List.forallb (fun p=>quiet (snd p)) us=true -> costs k j false us=0.
Proof. induction us as [|[U st] us IH];intros j Q;[reflexivity|]. cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [costs cost]. destruct st;try discriminate Q0;exact (IH _ Q). Qed.
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma sum_small : 16*(cost k 0 true+cost k 1 true+cost k 2 true)<=T.
Proof.
 destruct (lin3xs4_rows.scale_big n0 z Kz ltac:(clear - Z2;lia)) as (_ & TC). pose proof k7 as K.
 assert (TP:64*Pnx (Pnx (Pnx P))<=T).
 { rewrite <-(lin3i48_shape.scale_top k z). destruct z as [|[|z0]];[lia|lia|]. cbn [Nat.add lin3f27_fold.liftP].
   pose proof (lin3i49_form.lift_le z0 (Pnx (Pnx (Pnx (Pnx (Pnx (Pnx P))))))) as L. unfold Pnx in *. lia. }
 unfold cost. rewrite (lin3xu0_row.row_next_size k 1 K ltac:(lia)),(lin3xu0_row.row_next_size k 0 K ltac:(lia)). change (dP (rD k 0)) with (Pnx P).
 destruct (lin3xu0_row.date_stop k 0 K) as (L0 & _). destruct (lin3xu0_row.date_stop k 1 K) as (L1 & _).
 change (rM k 2) with (thirdLength (rU k 1)). change (rM k 1) with (thirdLength (rU k 0)) in *.
 assert (H0:rM k 0<=C/4+1) by (change (rM k 0) with (S (finalK k));unfold lin3e668_law.finalCall;pose proof (Nat.Div0.div_le_mono (C-12) C 4 ltac:(lia));lia).
 assert (H1:thirdLength (rU k 0)<=rU k 0) by (unfold lin3e565_tail.thirdLength;apply Nat.Div0.div_le_upper_bound;lia).
 assert (H2:thirdLength (rU k 1)<=rU k 1) by (unfold lin3e565_tail.thirdLength;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (Nat.div_mod_eq C 4) as D1. pose proof (lin3xu0_row.row_wide k 0 K ltac:(lia)) as Pb.
 revert TP TC L0 L1 H0 H1 H2 D1 Pb. change (dP (rD k 0)) with (Pnx P). unfold Pnx. generalize T (rM k 0) (rU k 0) (rU k 1) (thirdLength (rU k 0)) (thirdLength (rU k 1)) P C (C/4) (C mod 4). clear. intros. lia.
Qed.
Definition lowCarry (us:list (Z*rstate)) : bool := List.forallb (fun p=>negb (isCarry (snd p))) (List.skipn 2 us).
Lemma costs_none us : forall j,List.forallb (fun p=>negb (isCarry (snd p))) us=true -> costs k j false us=0.
Proof. induction us as [|[U st] us IH];intros j Q;[reflexivity|]. cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [costs cost]. destruct st;try discriminate Q0;exact (IH _ Q). Qed.
Lemma costs_low b us : lowCarry us=true -> costs k 0 b us<=cost k 0 true+cost k 1 true+cost k 2 true.
Proof.
 intro Q. assert (M:forall j c,cost k j c<=cost k j true) by (intros j [|];[apply le_n|apply Nat.le_0_l]).
 destruct us as [|[U0 s0] [|[U1 s1] us]];cbn [costs].
 - lia.
 - pose proof (M 0 b). lia.
 - unfold lowCarry in Q. cbn [List.skipn] in Q. destruct us as [|[U2 s2] us].
   + cbn [costs]. pose proof (M 0 b). pose proof (M 1 (isCarry s0)). lia.
   + cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [costs]. destruct (isCarry s2);[discriminate Q0|]. rewrite (costs_none us 3 Q).
     pose proof (M 0 b). pose proof (M 1 (isCarry s0)). pose proof (M 2 (isCarry s1)). lia.
Qed.
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
(* RowsOK for any mix of states *)
Theorem rows_ok (X M:Z) tb b us f : (Z.of_nat k<=1000000)%Z -> lin3e83_law.pK k=X -> (forall j,tb j=lin3w48_fast.direct k X j) -> Z.of_nat (rM k 0)=M -> (b=true -> raisedOK k 0) -> (b=true -> f<>FV) ->
 length us=3+z -> lowCarry us=true -> rowsS k X tb 0 b M us=true -> List.last (rowsFr f us) f=F1 -> RowsOK n0 z f (rowsV k 0 b us).
Proof.
 intros Kb EX Tb EM Rs Nf Ln Lc T La. pose proof k7 as K.
 destruct (rows_sound k X tb K Kb EX Tb us 0 b M f ltac:(clear - Ln Kz;lia) EM Rs Nf T) as (Fs & Lk).
 assert (Lv:length (rowsV k 0 b us)=3+z).
 { rewrite <-Ln. clear. generalize 0,b. induction us as [|[U st] us IH];intros j c;[reflexivity|]. cbn [rowsV length]. f_equal. apply IH. }
 split;[exact Lv|]. split.
 - rewrite (old_rows k z K),<-Ln. pose proof (rowsV_grow k us K 0 b Fs) as G. pose proof (costs_low b us Lc) as Co. pose proof sum_small as Sm. lia.
 - exists 3. intros lo hi Lo Hi. change (Pnx P) with (dP (rD k 0)) in Hi|-*. change (10+Z.of_nat 0)%Z with 10%Z in Lk.
   pose proof (lin3xt0_tall.links_ok _ _ _ _ _ lo hi Lk) as Ok. rewrite Lv in Ok. change (dP (rD k 0)) with (Pnx P) in Ok at 1.
   rewrite (lin3i48_shape.scale_top k z) in Ok. specialize (Ok Lo ltac:(clear - Hi;lia)).
   rewrite lin3xt0_rows.last_map,La in Ok. exact Ok.
Qed.
End Level.
