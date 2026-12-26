From L3 Require lin3e20_zone lin3e233_train lin3e257_budget lin3e279_rows lin3e288_class lin3e297_weight lin3e366_train lin3e38_lvl lin3e41_tow lin3e422_light lin3e42_fast lin3e525_tick lin3e552_max lin3e565_seed lin3e582_path lin3e584_plan lin3e597_height.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e422_light lin3e582_path lin3e279_rows lin3e297_weight lin3e288_class lin3e552_max lin3e525_tick lin3e42_fast lin3e20_zone lin3e257_budget lin3e233_train lin3e366_train lin3e597_height lin3e565_seed lin3e41_tow lin3e584_plan lin3e38_lvl.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e258_forecast.forecast lin3e257_gate.outR lin3e230_cost.thirdGap lin3e93_sweep.p4 lin3e292_price.weight.
Lemma short_light d ds row ss r P :
 RegA P -> child_size (d::ds)=S (Pnx P) ->
 shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r.
Proof.
 revert d row ss r. induction ds as [|e ds IH]; intros d [[[rs G] [g|]] [gf|]] ss r A S0 T;try contradiction.
 - destruct ss;[|destruct T;contradiction].
   change (S (Pnx (dP d))=S (Pnx P)) in S0.
   assert (D:dP d=P) by (unfold Pnx in S0;lia). subst P.
   destruct T as (((B & _ & E) & _ & H & F) & _ & _ & L).
   pose proof (last_bounded _ _ _ B) as U. unfold lastPaid in E.
   rewrite E in U. pose proof (max_width _ (proj1 B)).
   unfold light_rows,light. cbn [brief]. apply weight_limit.
   + exact A.
   + lia.
   + exact (proj1 H).
   + rewrite Z2N.id by exact F. exact L.
 - destruct ss as [|u ss];[destruct T;contradiction|].
   exact (IH e u ss _ A S0 (proj2 (proj2 T))).
Qed.
Lemma last_profile k ds :
 7<=k -> sizeD (child_size ds) (contactHeight k-2)=altitude k 1 ->
 RegA (PL k 4) /\ child_size ds=S (Pnx (PL k 4)).
Proof.
 intros K H. split;[apply regA_PL;lia|].
 change (PL k 4) with (Pnx (thirdSize k)).
 destruct (first_cost k) as [E D]. unfold sizeD,z3 in H. unfold Pnx in *. lia.
Qed.
