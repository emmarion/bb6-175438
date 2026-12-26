From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e236_fresh lin3e241_size lin3e244_cap lin3e243_affine lin3e243_range lin3e245_window lin3e251_loaded lin3e251_loop lin3e251_offer.
Import ListNotations.
From L3 Require Import lin3e252_tiny lin3e252_amount lin3e252_class lin3e253_transfer lin3e245_fund lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem placed_balance n r H u xs y b h :
 let ka:=level n in let z:=fill3 ka r u xs y in let d:=shift3 ka (3+u) r in
 let v:=budget4 ka (last xs 0%Z) in
 xs<>[] -> length xs<=u -> (2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length xs))%Z ->
 10+length xs+u<=H -> series3 ka r H -> lifts3 ka 3 ->
 aligned3 ka (shift3 ka u r) (freshL xs y) ->
 (p4 (odd4 n)<=Z.of_nat y)%Z -> issued4 ka d z b h ->
 allows4 ka v /\ syncedAt ka (rebuilt3 ka d z) (N.to_nat b) v.
Proof.
 intros ka z d v X D U L F W A Y (g & gf & rho & m & s & inc & Z0 & M & -> & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 split;[exact (saved4_guard ka r H u xs y K X F L D U A)|].
 pose proof (proj2 (fill3_guards n xs r H u y 3 ltac:(lia) F W Y A)) as Paid.
 change (funded3 ka y z) in Paid. unfold funded3 in Paid. rewrite Z0 in Paid.
 exact (proj1 (proj2 (transfer4 ka r H u xs y g gf rho m s inc K X F ltac:(lia)
   A Z0 M (proj2 (proj2 Paid))))).
Qed.
