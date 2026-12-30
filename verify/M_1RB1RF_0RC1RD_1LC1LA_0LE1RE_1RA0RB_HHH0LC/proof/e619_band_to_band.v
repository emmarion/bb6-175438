(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf
 e39_to_w48_pow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e619_fee.
Import lin3e213_train lin3e230_cost lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_balance lin3e297_threshold lin3e214_end.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma fee_bounds f x : RegA (dP f) -> loneAdmission f x ->
 let P:=dP f in 0<mergeFee P x<=3072*p4 (P+P).
Proof.
 intros R A P. destruct (proj2 (lone_range _ _ A)) as [X L].
 pose proof (merge_floor _ _ R X) as F.
 pose proof (cost_merge _ _ R L) as G.
 destruct (cost_child _ R) as (_ & H & B).
 destruct (costs_positive _ (proj1 R)) as [K T].
 rewrite <-p4plus in G,B. pose proof (four_pos (P+P)).
 unfold mergeFee,P. lia.
Qed.
End lin3e619_fee.

Module lin3e619_band.
Import lin3e20_zone lin3e213_train lin3e230_cost lin3e41_tow lin3e42_fast lin3e537_cross lin3e614_save
 lin3e619_balance lin3e619_fee lin3e93_sweep.
Local Open Scope Z_scope.
Theorem transfer_short f x u :
 let P:=dP f in let h:=thirdGap P (savedWord P x u) in
 RegA P -> loneAdmission f x -> largeEntry P u ->
 (0<=h /\ 2*h<p4 (S (Pnx P))) /\ lin3e261_birth.seedRoom f u.
Proof.
 intros P h R A [L H]. pose proof (fee_bounds f x R A) as B. fold P in B.
 assert (Seed:lin3e261_birth.seedRoom f u).
 { apply (lin3e413_seed.seed_upper f u R (proj1 (proj1 A))). fold P. lia. }
 split;[|exact Seed]. unfold h,P in *. rewrite (merge_balance _ _ _ Seed A),fourS. lia.
Qed.
End lin3e619_band.
