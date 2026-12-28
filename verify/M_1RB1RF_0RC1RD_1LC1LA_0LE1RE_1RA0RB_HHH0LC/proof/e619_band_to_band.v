(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf
 e27_to_e38_up e39_to_w48_pow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e619_cut.
Import lin3e20_zone lin3e213_train lin3e93_sweep lin3e619_balance lin3e619_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 mergeFee.
Definition shortEnd P x := mergeFee P x+2*p4 (Pnx P).
Lemma short_exact P x u : shortInterval P x u <-> mergeFee P x<=u<shortEnd P x.
Proof. unfold shortInterval,shortEnd. rewrite fourS. lia. Qed.
End lin3e619_cut.

Module lin3e619_fee.
Import lin3e213_train lin3e230_cost lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_balance lin3e297_threshold lin3e214_end.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL savedWord lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 thirdGap lin3e35_kap.P0K.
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
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e288_reserve lin3e525_tick lin3e537_cross lin3e570_slots lin3e572_short lin3e566_core lin3e582_route
 lin3e583_block lin3e93_sweep lin3e614_save lin3e619_guard lin3e216_room lin3e274_return lin3e619_cut lin3e214_end lin3e619_fee lin3e297_saved
 lin3e297_interval.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma transfer_band P v a b z g :
 let C:=Pnx P in let u:=further P z g (save P (N.of_nat v) a b) in
 RegA P -> wideCredit P v -> Z.of_nat v<=p4 (Pnx C) ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 route P z g ->
 3072*p4 (C+C)<=u<=2*p4 (Pnx C).
Proof.
 intros C u R L V A K B U (X & H & _).
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M.
 pose proof (bill_interval _ _ _ R X H) as F.
 pose proof (lin3e274_return.next_scale P) as T. rewrite <-p4plus in T.
 assert (G:(S C<=C+C)%nat) by (unfold C,Pnx;lia).
 pose proof (compare_p4 _ _ G) as J. fold C in F,T.
 unfold wideCredit in L.
 replace (4+PEof (Pnx P))%nat with (8+(C+C))%nat in L by (unfold C,PEof;lia).
 rewrite p4plus in L. change (p4 8) with 65536 in L.
 rewrite <-p4_eq in K. pose proof (compare_p4 P (Pnx C) ltac:(unfold C,Pnx;lia)).
 replace (Z.of_N (N.of_nat v)) with (Z.of_nat v) in M by lia.
 unfold u,further. lia.
Qed.
Theorem transfer_short d r h v f :
 let P:=dP d in let t:=localDate h in let u:=sentAt d r t (N.of_nat v) in
 RegA P -> wideCredit P v -> Z.of_nat v<=p4 (Pnx (Pnx P)) ->
 routePaid d r h -> dP f=Pnx P -> RegA (dP f) ->
 LvD f -> forall x,loneAdmission f x -> shortInterval (dP f) x u /\ lin3e261_birth.seedRoom f u.
Proof.
 intros P t u R W Top (F & L) E K Valid x X.
 destruct (price_cap d r t (F t ltac:(unfold t;lia))) as [A V].
 destruct (price_cap d r (S t) (F (S t) ltac:(unfold t;lia))) as [B U].
 pose proof (transfer_band _ _ _ _ _ _ R W Top A V B U L) as D.
 change (3072*p4 (Pnx P+Pnx P)<=u<=2*p4 (Pnx (Pnx P))) in D.
 rewrite <-E in D. pose proof (fee_bounds f x K X).
 split.
 - rewrite short_exact. unfold shortEnd. lia.
 - apply (lin3e413_seed.seed_upper f u K Valid). lia.
Qed.
End lin3e619_band.
