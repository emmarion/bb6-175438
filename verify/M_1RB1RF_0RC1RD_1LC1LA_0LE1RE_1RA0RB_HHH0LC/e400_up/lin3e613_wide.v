From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e20_zone lin3e42_fast lin3e227_upper lin3e229_hit lin3e274_return lin3e288_reserve lin3e297_saved lin3e297_interval lin3e299_loose lin3e525_tick lin3e536_flow lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition spill P v := forall a b x g,
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 let r:=further P x g (save P (N.of_nat v) a b) in
 p4 (PEof (Pnx P))<=r-tollL (Pnx P) /\ ~narrowSeed (Pnx P) r.
Theorem wide_save P v :
 RegA P -> p4 (S (PEof (Pnx P)))<=Z.of_nat v -> spill P v.
Proof.
 intros R L a b x g A B U H V r.
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 pose proof (lin3e299_loose.toll_room _ (proj2 (proj2 R))) as J.
 pose proof (compare_p4 (3+S (Pnx P)) (PEof (Pnx P)) ltac:(unfold PEof;lia)) as D.
 rewrite p4plus in D. change (p4 3) with 64 in D.
 pose proof (four_pos (S (Pnx P))). rewrite fourS in L.
 unfold narrowSeed,r,further. lia.
Qed.
