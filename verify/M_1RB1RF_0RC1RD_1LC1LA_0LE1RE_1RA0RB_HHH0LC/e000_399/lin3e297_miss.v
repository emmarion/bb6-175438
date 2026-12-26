From L3 Require lin3e20_zone lin3e213_train lin3e257_budget lin3e257_forget lin3e257_jump lin3e257_peak lin3e277_rows lin3e287_limit lin3e287_test lin3e292_room lin3e297_band lin3e297_offer lin3e297_threshold lin3e38_up lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e213_train lin3e42_fast lin3e41_tow lin3e20_zone lin3e292_room.
Import ListNotations.
From L3 Require Import lin3e297_threshold lin3e257_budget lin3e257_forget lin3e257_peak lin3e257_jump lin3e287_limit lin3e287_test lin3e297_offer lin3e277_rows lin3e297_band lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque atR sizeTest collision lin3e273_local.payable lin3e258_forecast.forecast open_row.
Local Transparent open_row.
Theorem no_open d e r row j G p :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in let t:=atR d 3 (r,s) in
 LvD d -> RegA P -> dP e=Pnx P -> RegA (dP e) -> 0<=dM e ->
 separation q p -> between_sizes P p G ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 ~open_row d e r s /\
 (prices d 1 r s ->
   8*p4 q<new_offer d r s<200*p4 (dP e+dP e) /\
   p4 (p+q)<=2*new_offer d r s<=16386*p4 (p+q) /\
   ~lin3e277_rows.last_test d (fst t) (snd t)).
Proof.
 intros s P q t L R E F D A B H K W.
 assert (Y:prices d 1 r s -> 8*p4 q<new_offer d r s<200*p4 (dP e+dP e) /\
   p4 (p+q)<=2*new_offer d r s<=16386*p4 (p+q)).
 { intro C. rewrite E. exact (intermediate P p G _ A B (paid_offer d r row j G L R H K W C)). }
 split.
 - intros [C [_ [U _]]]. exact (Z.lt_asymm _ _ (birth_floor _ _ F D U) (proj2 (proj1 (Y C)))).
 - intro C. destruct (Y C) as [U V]. split;[exact U|]. split;[exact V|].
   intros T. destruct C as [M Z0]. specialize (Z0 0%nat (le_n _)).
   change (sizeTest d (jumpR d r s 3)<=dM d) in M.
   change (collision d (jumpR d r s 3)) in Z0.
   rewrite jump_exact in M,Z0 by exact (proj1 (proj2 L)).
   pose proof (short_offer _ _ _ R (proj2 (pay_split d t) (conj M Z0)) T) as S0.
   change (2*new_offer d r s<p4 q) in S0. pose proof (four_pos q). lia.
Qed.
