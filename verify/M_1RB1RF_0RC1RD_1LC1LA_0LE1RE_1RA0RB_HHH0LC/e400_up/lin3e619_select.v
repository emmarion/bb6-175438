From L3 Require lin3e20_zone lin3e38_lvl lin3e41_tow lin3e42_fast lin3e537_cross lin3e566_core lin3e570_slots lin3e583_block lin3e584_plan lin3e605_dispatch lin3e614_cap lin3e619_band lin3e619_guard lin3e619_width lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_slots lin3e566_core lin3e583_block lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e619_balance.savedWord lin3e271_full.train_cost lin3e619_balance.mergeFee.
From L3 Require Import lin3e619_guard.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e38_lvl lin3e584_plan lin3e605_dispatch lin3e614_cap.
Local Open Scope nat_scope.
Local Opaque altitude lin3e573_guard.nextHeight lin3e597_height.contactHeight lin3e35_kap.P0K.
From L3 Require Import lin3e619_band lin3e619_width.
Local Open Scope nat_scope.
Definition boundedPayment k q v :=
 let e:=altitude k 1 in (p4 (q+e)<=Z.of_nat v<=p4 (q+e+16))%Z.
Theorem select_short k bare q gd v d r h f x :
 let u:=sentAt d r (localDate h) (N.of_nat v) in
 inRange k bare q gd -> boundedPayment k q v ->
 dP d=PL k 4 -> RegA (dP d) -> routePaid d r h ->
 dP f=Pnx (dP d) -> RegA (dP f) -> loneAdmission f x ->
 shortInterval (dP f) x u.
Proof.
 intros u G [Lo Hi] E R T J F A.
 refine (transfer_short d r h v f R _ _ T J F x A).
 - rewrite E. exact (credit_level _ _ _ _ (proj1 G) Lo).
 - rewrite E. exact (price_ceiling _ _ _ _ _ G Hi).
Qed.
