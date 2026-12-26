From L3 Require lin3e40_w4 lin3e41_tow lin3e584_plan lin3e584_row lin3e653_find lin3e725_tag lin3e729_caller lin3e735_read lin3e735_train lin3e763_facts lin3f34_rows lin3f59_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e729_caller lin3e653_find lin3e725_tag lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Lemma cut_gaps d r u m v :
 lin3f59_rows.basicRow (d,r,u,m,v) -> 0<u -> pricesFit d r u (u/2).
Proof.
 intros (_ & R & Pl & M & _ & F) U.
 exact (lin3e735_train.original_prices d r u Pl U (lin3e735_read.marker_room d R M) (F (u-1) ltac:(lia))).
Qed.
Local Transparent returnFields.
Local Opaque returnFields.
Lemma basic_cut k z u :
 7<=k -> z+6<=k -> limitAt (profile k z) (amount k z) u=u ->
 lin3f59_rows.basicRow (profile k z,amount k z,u,u,returnFields (profile k z) (amount k z) u).
Proof.
 intros K Z0 E. pose proof (lin3f59_rows.profile_basic k z u K Z0) as B.
 unfold lin3f34_rows.rowOf in B. rewrite E in B. exact B.
Qed.
Lemma lam_profile k z a : 1<=z -> k=z+a+6 -> (2<=dlam (profile k z))%Z.
Proof.
 intros Z0 E. destruct (proj1 (proj1 (lin3e763_facts.generated_facts k z a Z0 E))) as (_ & Lm & _).
 rewrite Lm. apply lin3e40_w4.lamT_ge.
Qed.
