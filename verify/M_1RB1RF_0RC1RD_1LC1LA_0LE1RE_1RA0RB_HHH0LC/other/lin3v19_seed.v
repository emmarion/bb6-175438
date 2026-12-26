From L3 Require lin3e257_measured lin3e259_index lin3e35_kap lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e669_origin lin3e671_law lin3e696_law lin3e696_room lin3e699_bound lin3e699_guard lin3e716_iter lin3e718_law lin3e719_rewind lin3e787_seed lin3e787_stop lin3f16_older lin3f18_sweep lin3i09_last.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e35_kap lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e659_bound lin3e663_drift lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e696_law lin3e719_rewind lin3e787_seed lin3e787_stop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Theorem seed_sweep_two k U u m base :
 let q:=lastTurn k in
 7<=k -> chooseStop k q=CrossTwo -> rootCase k (rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 rootDate k<=u /\ u<q /\ m<=P0K k /\ sweepable k u m (S (q-u)).
Proof.
 intros q K Stop Choice Gap Seed. set (C:=rootDate k). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (seed_cases k U u m base Choice Seed) as Case.
 destruct (seed_keep k u m K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 assert (Lm:0<wideMarker d r q).
 { apply (lin3i09_last.two_marker k q K eq_refl).
   unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-u -> 0<wideMarker d r (u+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (u+a) 0 (q-(u+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (u+a+(q-(u+a))) with q in I by lia. lia. }
 split;[lia|]. split;[lia|]. split.
 { unfold seedCase in Case. cbv zeta in Case. fold C in Case.
   assert (m<=S (markerAt 2 C)) by (destruct Case as [(_ & _ & ->)|[(_ & _ & _ & ->)|(_ & _ & ->)]];lia).
   unfold markerAt in *;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia. }
 intros a J. cbv zeta. fold d r.
 split;[exact (Pos a ltac:(lia))|]. split;[|split;[exact (Ready a)|]].
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj1 (first_row k u m K Case Gap P0)).
   + destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (u+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r u a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj2 (first_row k u m K Case Gap P0)).
   + rewrite Nat.add_succ_r. exact (previous_valid k (u+a) K).
Qed.
