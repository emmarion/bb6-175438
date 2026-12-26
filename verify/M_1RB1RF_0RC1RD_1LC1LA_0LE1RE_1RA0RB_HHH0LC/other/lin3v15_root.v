From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e548_cut lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e714_train lin3e720_land lin3e724_origin lin3f27_link lin3i08_join lin3i09_slots lin3i20_kinds lin3i24_root lin3i42_link lin3v10_slot lin3v13_link lin3v13_root.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e668_law lin3e695_law lin3e699_guard lin3e671_law lin3e720_land.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Theorem root_slots_three k C :
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.F1,3).
Proof.
 intros K F L M.
 destruct (lin3i24_root.third_facts k C K F L M) as (_ & Pair).
 rewrite (lin3i24_root.third_slots k C ltac:(lia) L M). cbv zeta.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|exact Pair].
Qed.
Theorem root_slots_zeroG k C :
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=0 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FE,3).
Proof.
 intros K F L M. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 split;[|reflexivity].
 split;[exact (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V))|exact I].
Qed.
Theorem root_slots_any k C :
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C).
Proof.
 intros K F L.
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:M;[| | | |lia].
 - exact (proj1 (root_slots_zeroG k C K F L M)).
 - exact (proj1 (lin3v10_slot.root_slots_one k C K F L M)).
 - pose proof (lin3i09_slots.root_slots_two k C K F L M) as W.
   rewrite (lin3i09_slots.slots_two k C L M) in W |- *. cbv zeta in W |- *.
   destruct W as (_ & W). exact (conj eq_refl W).
 - exact (proj1 (root_slots_three k C K F L M)).
Qed.
Theorem root_guard_any k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootFirst k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\
 lin3v13_link.rowGuardV 9 d r C (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Nf Lo Hi.
 pose proof (root_slots_any k C K (root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 exact (lin3v13_root.root_guardV k fr lo hi K First Big Lq Nf Bg Lo Hi).
Qed.
