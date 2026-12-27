(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e224_to_e483_uniform e229_to_e302_slope e232_to_e493_land e246_to_i25_sizes e343_to_e695_law e39_to_w08_pow
 e437_to_e566_core e491_to_e706_join e522_to_e566_weight.
From L3 Require lin3e572_depth.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e577_block.
Import lin3e41_tow lin3e42_fast lin3e288_reserve lin3e566_stream lin3e570_row lin3e570_slots lin3e570_block lin3e566_core lin3e576_mixed lin3e549_fee.
Definition widePaid d r h :=
 (forall u,localDate h<=u<localDate h+4 -> rowFund d r u) /\
 allows d (rowPrice d r (localDate h+3)) (feeAt d r (localDate h)).
Lemma wide_lv d r h : widePaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (proj1 (F (localDate h) ltac:(lia)))).
Qed.
Lemma wide_prices d r h :
 widePaid d r h -> payable4 d (rowCore d r h).
Proof.
 intro A. destruct (row_diagonal d r h (proj1 (proj2 (wide_lv _ _ _ A)))) as (B & C & D & E).
 destruct A as [F _]. unfold payable4. cbv zeta. rewrite <-B,<-C,<-D,<-E.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia))))
         (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia))))))).
Qed.
Lemma wide_rich d r h :
 RegA (dP d) -> widePaid d r h -> rich (dP d) (rowGap d r h).
Proof.
 intros R A. rewrite <-kept_gap by exact (proj1 (proj2 (wide_lv _ _ _ A))).
 destruct A as [F (f & _ & E & _ & _ & _ & _ & _ & _ & _ & U & _)].
 rewrite E in U. apply rich_return;[exact R| |exact U].
 exact (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia)))).
Qed.
Lemma wide_ready d r h :
 RegA (dP d) -> widePaid d r h -> widePaid d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (wide_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (wide_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (wide_prices _ _ _ B) (wide_rich _ _ _ R A)).
Qed.
Local Opaque lin3e271_full.train_cost save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill toRow.
Local Strategy -100 [rowSend].
End lin3e577_block.

Module lin3e577_depth.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e572_step lin3e576_mixed lin3e577_block lin3e572_depth.
Definition wideGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ combinedGate d r /\
 (forall l,l<=m -> widePaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
Definition wideLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 wideGuard d (base x) i (limit x) (limit y) (height x).
End lin3e577_depth.
