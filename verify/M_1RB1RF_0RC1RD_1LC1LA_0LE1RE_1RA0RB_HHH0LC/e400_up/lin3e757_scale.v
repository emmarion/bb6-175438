From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e476_step lin3e584_plan lin3e626_kind lin3e681_map lin3e681_scale lin3e684_advance lin3e711_scale lin3e738_fund lin3e739_last lin3e739_merge lin3e741_law lin3e741_ready lin3e742_level lin3e743_room lin3e756_seven lin3e756_wide lin3e757_bound lin3e757_train lin3e757_word lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e584_plan lin3e221_loop lin3e476_step.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
From L3 Require Import lin3e626_kind lin3e681_map lin3e681_scale lin3e684_advance.
Local Open Scope nat_scope.
Local Opaque suffix lin3e740_train.trainRoom lin3e740_train.endSize lin3e741_train.bareEnd afterSweep leafAt.
From L3 Require Import lin3e756_wide.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo lin3e653_site.selected lin3e654_focus.pinned lin3e655_edge.lastTail lin3e682_model.cutoff lin3e682_law.atCutoff.
From L3 Require Import lin3e20_zone lin3e711_scale lin3e739_merge lin3e739_last lin3e741_law lin3e741_ready lin3e742_level lin3e743_room.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e729_outer.baseRear lin3e738_frame.childExact lin3e729_law.preservedEdge lin3e739_frame.pricedEdge rearKind rearWidth rearDigit finalScale atSuffix asFrozen.
From L3 Require Import lin3e738_fund lin3e756_seven lin3e757_bound lin3e757_train lin3e757_word.
Local Open Scope nat_scope.
Local Opaque measuredRear lin3e687_row.dbAt.
Lemma final_ceiling t u :
 eightBand u -> ceiling 4 1 t u (PEof finalScale).
Proof.
 intro B. unfold ceiling. change (level 4) with 8. change (S 1) with 2.
 unfold eightBand in B. destruct next_prices as [L H]. unfold reserve_at.
 assert (Z.of_nat (PEof finalScale)=2057983316%Z).
 { change (Z.of_nat (2*(4*savedP 7+8)+4)=2057983316%Z). pose proof saved_size. lia. }
 destruct t;lia.
Qed.
Theorem paid_suffix r d v R c :
 let t:=asFrozen r d in let u:=eightSize r d in
 d<4 -> c0 -[tm]->+ c -> suffix (rearKind r d) (rearWidth r d)=den R 0inf ->
 measuredRear (altitude 8 2) 4 (PEof finalScale) atSuffix (rearDigit v) R c ->
 sizes8 r t u /\ exists dst T I,c -[tm]->+ dst /\ afterSweep 4 t u T I dst /\
 Wide 4 t u (outGap 4 t u T I) (outDigit t T I) 1 Inner dst.
Proof.
 intros t u D Run Tail A.
 destruct (eight_sizes r d) as (K & Room & Band).
 destruct (branch_ready t u Band credit_eight) as (Depth & Pay & Size).
 pose proof (final_ceiling t u Band) as C.
 split;[exists d;exact (conj D (conj eq_refl (conj eq_refl (conj Band Depth))))|].
 rewrite K in Tail. unfold u,t,eightSize in *. destruct (asFrozen r d).
 - exact (measured_B 4 1 _ _ _ _ _ _ ltac:(lia) Room Pay Size Run Tail C A).
 - assert (L:altitude (level 4) 1+100<=atSuffix).
   { change (ceilingAt 8+100<=atSuffix). pose proof (proj1 (proj2 seven_scale)). pose proof last_size. lia. }
   exact (measured_markers 4 1 1 _ _ _ _ _ _ (le_n 8) (le_n 1) ltac:(unfold level;lia) L Room Pay Run Tail C A).
Qed.
