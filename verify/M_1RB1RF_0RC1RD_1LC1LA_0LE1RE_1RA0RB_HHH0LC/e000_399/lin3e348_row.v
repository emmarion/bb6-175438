From L3 Require lin3e20_zone lin3e257_budget lin3e258_scale lin3e259_index lin3e263_scheme lin3e287_limit lin3e288_class lin3e288_group lin3e288_lifts lin3e290_peak lin3e292_room lin3e297_offer lin3e301_hit lin3e348_amount lin3e348_offer lin3e38_sz lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e38_sz lin3e41_tow lin3e20_zone lin3e292_room.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e288_class lin3e287_limit lin3e288_group lin3e297_offer lin3e348_amount lin3e301_hit lin3e290_peak lin3e288_lifts lin3e348_offer lin3e258_scale lin3e263_scheme lin3e259_index.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid_window d p (s:lin3e257_budget.fields) :=
 let '(_,G,_,_):=s in window4 p (S (Pnx (dP d))) G.
Local Opaque lin3e257_peak.sizeTest collision new_offer.
Theorem row_offer d r row s p mode Q :
 LvD d -> fixedClass d -> regular d -> lin3e288_lifts.gates d ->
 (Z.of_nat (dP d) mod 4=0)%Z -> RegSz (Pnx (dP d)) ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 dated mode Q (brief row) -> clockAt Q=0 -> fits_at d mode Q r 4 ->
 loaded d s -> separation (S (Pnx (dP d))) p -> paid_window d p s ->
 settles (dP d) p (new_offer d r s).
Proof.
 intros D K R B M S0 I0 F E A C J L Sep W.
 pose proof (eq_trans (proj1 (proj2 A)) C) as V. rewrite E in V.
 assert (P:prices d 1 r s).
 { rewrite <- E. rewrite <- E in L.
   pose proof (proj1 (loaded_collision _ _ _ _ _ D K I0 F R B L A C J)) as U.
   split;[exact (proj2 (last_test _ _ _ _ _ _ D A) J ltac:(lia))|].
   intros [|i] H;[exact U|lia]. }
 destruct s as [[[j G] [g|]] [a|]];try discriminate V.
 exact (offer_paid _ _ _ _ _ _ D (proj1 R) M S0 I0 F E P L Sep W).
Qed.
