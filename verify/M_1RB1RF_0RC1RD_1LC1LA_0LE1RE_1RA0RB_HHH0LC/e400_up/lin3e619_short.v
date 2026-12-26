From L3 Require lin3e229_hit lin3e261_birth lin3e271_full lin3e41_tow lin3e42_fast lin3e521_scale lin3e525_tick lin3e526_scan lin3e537_cross lin3e552_scan lin3e582_flow lin3e583_four lin3e614_seed lin3e619_balance lin3e619_guard lin3e619_place lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e537_cross lin3e521_scale lin3e582_flow lin3e552_scan lin3e583_four lin3e93_sweep lin3e261_birth lin3e614_seed lin3e271_full.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
From L3 Require Import lin3e619_balance lin3e619_place.
Local Open Scope nat_scope.
Local Opaque savedWord train_cost mergeFee.
From L3 Require Import lin3e619_guard.
Local Open Scope nat_scope.
Local Opaque hitY hitValue lin3e230_cost.thirdGap.
Definition armed d u x y r z :=
 let P:=dP d in
 RegA P /\ seedRoom d u /\ loneAdmission d x /\ budgeted d y [] /\
 scanned d r [y] /\ lastPaid P r [y]=z /\ hitReady P (hitY P x y z).
Lemma place_visit d u x y a p :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 routeAt (dP d) y a p (merged (dP d) x u) a p (readyPair (dP d) x y u).
Proof.
 intros S0 A B. apply ascendAt. exact (rise_sound _ _ _ _ (proj1 (arm_pair d x y u S0 A B))).
Qed.
Theorem short_pair d u x y r z p :
 let P:=dP d in
 armed d u x y r z -> shortInterval P x u ->
 (4*hitY P x y z<=p4 (2*S P+2))%Z -> spacing P p ->
 exists w,routeAt P r true (dbHeight P p) (readyPair P x y u) false (dvHeight P p) w /\
    observed P r (readyPair P x y u) w /\ w<>[] /\ List.tl w=[].
Proof.
 intros P (R & H & A & B & D & E & F) J L Size.
 refine (route_choice d r [y] z (train_cost P x y) (savedWord P x u) p
    ltac:(pose proof (proj1 (proj1 R));lia) D E (proj2 (arm_pair _ _ _ _ H A B))
    (proj2 (pair_route _ _ _ _ R A B) F) _ (proj2 (interval_exact _ _ _ H A) J) Size).
 unfold P. rewrite (pair_hit _ _ _ _ R A B). exact L.
Qed.
