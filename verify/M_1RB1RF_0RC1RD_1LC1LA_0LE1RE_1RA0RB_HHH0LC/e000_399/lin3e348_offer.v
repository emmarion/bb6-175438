From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_upper lin3e38_sz lin3e42_fast lin3e41_tow lin3e20_zone lin3e292_room lin3e288_reserve.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e257_peak lin3e257_jump lin3e257_counts lin3e288_class lin3e287_limit lin3e297_offer lin3e348_amount lin3e348_residue lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition settles P p u :=
 let A:=p4 (p+S (Pnx P)) in
 (u-tollL (Pnx P)) mod 4=1 /\ 256*A<=u-tollL (Pnx P)<=512*A.
Local Opaque sizeTest nonneg collision.
Lemma offer_paid d r row j G p :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in
 LvD d -> RegA P -> Z.of_nat P mod 4=0 -> RegSz (Pnx P) ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 prices d 1 r s -> rich P G -> separation q p -> window4 p q G ->
 settles P p (new_offer d r s).
Proof.
 intros s P q D R M S0 H F E Pay T Sep W.
 pose proof (paid_offer _ _ _ _ _ D R H F E Pay) as Limit.
 split;[|exact (offer_bounds _ _ _ _ S0 Sep W Limit)].
 destruct Pay as [U C]. specialize (C 0%nat (le_n _)).
 change (sizeTest d (jumpR d r s 3)<=dM d) in U.
 change (collision d (jumpR d r s 3)) in C.
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in U,C by exact L.
 pose proof (input_nonneg _ _ _ D H F) as N0. rewrite E in N0.
 pose proof (peak d (r,s) 0 1 L N0 ltac:(lia)) as A.
 pose proof (peak d (r,s) 1 3 L N0 ltac:(lia)) as B.
 assert (V:valid_exit d (sizeTest d (r,s))).
 { rewrite <-E. apply (valid_size d row r D H F). rewrite E.
   change (sizeTest d (atR d 0 (r,s))<=dM d). lia. }
 pose proof (proj1 (proj2 V)) as Pos.
 change (0<=sizeTest d (atR d 0 (r,s))) in Pos.
 pose proof (max_width d D) as Width.
 destruct (offer_formula d r j G C) as [_ Eq].
 fold s P in Eq. rewrite <- (proj2 W).
 exact (offer_mod P G (sizeTest d (atR d 0 (r,s))) (sizeTest d (atR d 1 (r,s)))
   _ _ _ R M S0 T Pos ltac:(lia) ltac:(unfold P;lia) Eq).
Qed.
