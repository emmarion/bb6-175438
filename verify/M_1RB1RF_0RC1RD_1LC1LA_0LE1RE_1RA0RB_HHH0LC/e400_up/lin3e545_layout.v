From L3 Require lin3e11_inv lin3e20_zone lin3e34_tr lin3e541_phase lin3e8_arith.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast.
From L3 Require Import lin3e8_arith lin3e11_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e541_phase.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
Local Open Scope nat_scope.
Definition positions (v:lev) := length (fst (fst v)).
Definition fitsRow A v :=
 4<=A /\ digitR v=A mod 4 /\ positions v+1=(A+1)/2.
Fixpoint built d A (z:list lev) : Prop :=
 match d,z with
 | 0,_=> True
 | S h,v::t=> fitsRow A v /\ built h (A/4) t
 | _,_=>False
 end.
Lemma fit_place A v w :
 fitsRow A v -> digitR v=0 \/ digitR v=2 ->
 digitR w=S (digitR v) -> positions w=S (positions v) ->
 fitsRow (S A) w /\ S A/4=A/4.
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)). lia.
Qed.
Lemma fit_drop A v w :
 fitsRow A v -> digitR v=1 \/ digitR v=3 ->
 digitR w=S (digitR v) mod 4 -> positions w=positions v ->
 fitsRow (S A) w /\
 (digitR v=1 -> S A/4=A/4) /\ (digitR v=3 -> S A/4=S (A/4)).
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)).
 destruct H as [F|F];rewrite F in E;[change (digitR w=2) in E|change (digitR w=0) in E];lia.
Qed.
Lemma marker_length P rs G a b :
 positions (lvOf P (rs,G,a,b))=S (length rs).
Proof.
 change (length (gapsOf P rs++[G])=S (length rs)).
 unfold gapsOf. rewrite app_length,map_length. cbn [length]. lia.
Qed.
Lemma more P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. rewrite trR_length,map_length. reflexivity. Qed.
Lemma same P r rs : length (removelast (newL P r rs))=length rs.
Proof. rewrite removelast_length,more. reflexivity. Qed.
