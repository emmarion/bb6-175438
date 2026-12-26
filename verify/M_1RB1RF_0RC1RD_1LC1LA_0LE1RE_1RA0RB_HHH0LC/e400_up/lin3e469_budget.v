From L3 Require lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e288_class lin3e289_part lin3e300_group lin3e300_plan lin3e336_rows lin3e344_last lin3e345_class lin3e345_join lin3e345_three lin3e346_four lin3e346_frozen lin3e346_reset lin3e391_top lin3e41_tow lin3e42_fast.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_peak lin3e257_forget lin3e257_jump lin3e258_scale lin3e289_part lin3e391_top lin3e288_class lin3e300_plan.
Import ListNotations.
From L3 Require Import lin3e336_rows lin3e42_fast lin3e346_reset lin3e345_join.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e227_relay.balanceAt lin3e316_place.behind TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e346_frozen lin3e345_three lin3e345_class lin3e344_last lin3e300_group lin3e346_four.
Local Open Scope nat_scope.
Local Opaque jumpR Reserve sizeTest.
Lemma reset_paid d r v x out :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d -> phaseR v=0 ->
 top_budget d r v 4 -> (x,out)=jumpR d r v 3 ->
 Reserve (dP d) (reset_top d x out).
Proof.
 intros D R B K P (N & M & s & <- & H & F) Eq.
 destruct (exits_four _ _ _ D K H F P M) as [X [Y Z0]].
 pose proof (after_four d r _ P (paid_margin d _ _ _ D R B X Y Z0
    (peak d _ 1 3 (proj1 (proj2 D)) N ltac:(lia)))) as A.
 rewrite jump_exact in Eq by exact (proj1 (proj2 D)).
 unfold new_top in A. rewrite <-Eq in A. exact A.
Qed.
Lemma charges_three d r v :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d -> phaseR v=0 ->
 top_budget d r v 3 -> Reserve (dP d) v ->
 Charges (dP d) (snd (jumpR d r v 3)).
Proof.
 intros D R B K P (N & M & s & <- & H & F) Q.
 destruct (exits_three _ _ _ D K H F P M) as [X Y].
 pose proof (earlier _ _ _ _ D N M O ltac:(lia)) as U.
 exact (both_high _ _ (triple_class d r _ P (train_band d _ _ D R B X Y))
   (after_three d r _ P D R B Q (valid_size _ _ _ D H F U) X)).
Qed.
