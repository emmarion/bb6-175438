From L3 Require lin3e20_zone lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e664_solid lin3e669_origin lin3e670_initial lin3e671_law lin3e675_zero lin3e696_room lin3e699_bound lin3e699_guard lin3e714_train lin3e716_iter lin3e716_turn lin3e725_tag lin3f10_guard lin3f16_older lin3f18_sweep lin3f27_link lin3h97_scan lin3i09_trail lin3i42_link lin3i49_form lin3v13_link lin3v13_scan lin3v15_empty.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e716_turn lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e670_initial lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Local Transparent lin3e675_zero.fitsRow.
Local Notation mk2 := (markerAt 2).
Theorem layer_plus k u m :
 let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> u<=q -> lin3h97_scan.guardsW d r u m (S (q-u)) ->
 lin3e716_iter.canKeep d r (S q) (wideMarker d r q) -> 0<wideMarker d r (S q) ->
 lin3h97_scan.guardsW d r u m (S (S q)-u).
Proof.
 intros d r q K U Sw Kp Pos. replace (S (S q)-u) with (S (S (q-u))) by lia.
 intros a A. destruct (Nat.eq_dec a (S (q-u))) as [E|E].
 - subst a. cbv zeta.
   change (savedCount d r u m (S (q-u))) with (wideMarker d r (u+(q-u))).
   replace (u+S (q-u)) with (S q) by lia. replace (u+(q-u)) with q by lia.
   split;[exact Pos|]. split;[exact Kp|].
   split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|]. left.
   destruct (Sw (q-u) ltac:(lia)) as (_ & Kq & _). cbv zeta in Kq.
   destruct Kq as (_ & _ & Fo & _). replace (u+(q-u)) with q in Fo by lia.
   destruct (bottom_ready k K) as [(D & _ & C & _) _].
   pose proof (proj2 (next_bar d r q 0 D C eq_refl Fo)) as B.
   change (retreat 0) with 17 in B. lia.
 - exact (Sw a ltac:(lia)).
Qed.
Lemma empty_keep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> rootEmpty k C ->
 forall t,lin3e716_iter.canKeep d r (S C+t) (savedCount d r (S C) (S (mk2 C)) t).
Proof.
 intros C d r K E.
 assert (Case:seedCase k (S C) (S (mk2 C))) by (right;right;split;[exact E|split;reflexivity]).
 exact (proj2 (seed_keep k _ _ K Case)).
Qed.
Lemma empty_before k : 7<=k -> S (rootDate k)<=lastTurn k.
Proof.
 intro K. pose proof (root_date k K) as F.
 pose proof (room_past k _ K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. pose proof (last_small k) as Ls. lia.
Qed.
Theorem empty_plus k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootEmpty k C -> 0<wideMarker d r (S q) ->
 S C<q /\ 0<wideMarker d r q /\ lin3e716_iter.canKeep d r (S q) (wideMarker d r q) /\
 lin3h97_scan.guardsW d r (S C) (S (mk2 C)) (S (S q)-S C).
Proof.
 intros C d r q K E Pos.
 pose proof (empty_before k K) as U. fold C q in U.
 pose proof (empty_keep k K E) as Ready. cbv zeta in Ready. fold C d r in Ready.
 assert (Lq:0<wideMarker d r q).
 { destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   destruct (bottom_ready k K) as [(D & _ & B0 & _) _].
   pose proof (proj2 (next_bar d r q 0 D B0 eq_refl Fo)) as B. lia. }
 destruct (lin3v15_empty.empty_layers k K Lq E) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (Ready (S (q-S C))) as Kp. cbn [savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia.
 split;[exact Cq|]. split;[exact Lq|]. split;[exact Kp|].
 exact (layer_plus k (S C) (S (mk2 C)) K U Sw Kp Pos).
Qed.
Theorem empty_side k :
 let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r q in
 7<=k -> rootEmpty k C ->
 lin3e664_solid.intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\
 lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q).
Proof.
 intros C q d r h K E.
 pose proof (empty_before k K) as U. fold C q in U.
 destruct (bottom_ready k K) as [V _].
 pose proof (empty_keep k K E (S (q-S C))) as Kp. cbv zeta in Kp. fold C d r in Kp. cbn [savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia.
 destruct Kp as (M & Fit & Fo & Di & Pe).
 split;[exact (proj1 (proj2 (usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
Theorem empty_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 let sv:=lin3v15_empty.emptySlot k in
 7<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (mk2 C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (S (mk2 C)) (S (S q)) sv (fr,3) lo hi /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.F1,3)).
Proof.
 intros C d r q sv K E Big Pos Nf Lo Hi.
 destruct (lin3v15_empty.empty_slots k K E ltac:(fold C;lia)) as [Bg Fr].
 destruct (empty_plus k K E Pos) as (Cq & Lq & _ & Sw). fold C d r q in Cq,Lq,Sw.
 split;[exact Cq|].
 split.
 { destruct E as [Ev _]. rewrite (lin3v15_empty.mk_even C Ev).
   pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia. }
 split;[|exact Fr].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (S (mk2 C)) (S (S q-S C))=wideMarker d r (S q)).
 { unfold lin3e716_iter.savedCount. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
