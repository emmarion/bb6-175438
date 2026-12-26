From L3 Require lin3e20_zone lin3e221_loop lin3e38_lvl lin3e41_tow lin3e584_row lin3e699_guard lin3e729_caller lin3f27_fold lin3f27_link lin3f34_rows lin3f68_rooms lin3i29_keep lin3v05_band lin3v19_floor lin3v19_hbot lin3v19_hchild.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e729_caller lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3e584_row.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e729_caller lin3f34_rows lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f68_rooms lin3f27_link lin3v19_hbot lin3v19_hchild.
Local Open Scope nat_scope.
Fixpoint rowsScale P (ws:list rowD) : Prop :=
 match ws with []=>True | (d,r,u,m,v)::ws'=>dP d=P /\ rowsScale (Pnx P) ws' end.
Lemma le_liftP n : forall P,P<=liftP n P.
Proof.
 induction n as [|a IH];intro P;[apply le_n|]. cbn [liftP]. pose proof (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Lemma mg_range ws : forall mg,(mg<=rowsMg mg ws<=mg+2*Z.of_nat (length ws))%Z.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intro mg;[cbn;lia|].
 cbn [rowsMg length]. pose proof (botMg_bound v) as B. pose proof (IH (mg+botMg v)%Z). lia.
Qed.
Lemma behind_scale k z : forall a,rowsScale (PL k (5+a)) (List.map (ordRow k) (List.seq a z)).
Proof.
 induction z as [|z IH];intro a;[exact I|].
 cbn [List.seq List.map rowsScale]. split.
 - reflexivity.
 - change (Pnx (PL k (5+a))) with (PL k (S (5+a))). replace (S (5+a)) with (5+S a) by lia. apply IH.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Lemma low_floor n z hh cb :
 let k:=level n in let q:=lastTurn k in let D:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 -> 2*D+64<=low10H n hh cb.
Proof.
 intros k q D K Hh.
 pose proof (lin3v19_floor.base_floor n z hh K Hh) as BF. cbv zeta in BF. fold k D in BF.
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & _ & _ & FL & _). cbv zeta in FL.
 unfold low10H. cbv zeta. fold k.
 match goal with |- _<=Nat.max ?a ?b =>
   pose proof (Nat.le_max_r a b) as MX;
   assert (BX:lin3v19_hbot.baseH n hh<=b) by (rewrite <-!Nat.add_assoc;apply Nat.le_add_r);
   revert MX BX;generalize (Nat.max a b),b end.
 intros mx bb MX BX. lia.
Qed.
Lemma mod_shift u : 9<=u -> (u-9) mod 4=match u mod 4 with 0=>3 | S c=>c end.
Proof.
 intro U. pose proof (Nat.div_mod_eq u 4) as E. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B.
 revert E B. generalize (u/4),(u mod 4). intros a c E B.
 destruct c as [|c].
 - symmetry. apply (Nat.mod_unique (u-9) 4 (a-3) 3);lia.
 - symmetry. apply (Nat.mod_unique (u-9) 4 (a-2) c);lia.
Qed.
Lemma kind_shape d r u : 9<=u ->
 lin3f68_rooms.fshape (returnFields d r u)=
 match u mod 4 with 1=>(false,false) | 2=>(true,false) | 3=>(false,true) | _=>(true,true) end.
Proof.
 intro U. rewrite (lin3i29_keep.shape_mod d r u U),(mod_shift u U).
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B.
 destruct (u mod 4) as [|[|[|[|c]]]];[reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.
