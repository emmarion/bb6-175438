From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e630_seed lin3e549_error lin3e570_slots.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e41_tow lin3e42_fast lin3e549_fee lin3e570_block lin3e635_phase.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_prices d r h :
 3<=h -> h mod 2=1 -> fourFund d r h -> payable4 d (anchor d r h).
Proof.
 intros H M A. destruct (odd_diag d r h (proj1 (proj2 (proj1 (proj1 (proj1 A h ltac:(lia)))))) H M) as (B & C & D & E).
 destruct A as [F _]. unfold payable4. cbv zeta. rewrite <-B,<-C,<-D,<-E.
 exact (conj (proj1 (price_bounds d r (h) (F (h) ltac:(lia))))
   (conj (price_bounds d r (S (h)) (F (S (h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (h))) (F (S (S (h))) ltac:(lia))))
         (proj1 (price_bounds d r (h+3) (F (h+3) ltac:(lia))))))).
Qed.
Lemma odd_rich d r h :
 RegA (dP d) -> fourFund d r h -> rich (dP d) (keptAt d r h).
Proof.
 intros R A.
 destruct A as [F (_ & U & _)]. apply rich_return;[exact R| |exact U].
 exact (proj1 (price_bounds d r (h+3) (F (h+3) ltac:(lia)))).
Qed.
Lemma odd_plus h : h mod 2=1 -> (h+4) mod 2=1.
Proof. intro H. rewrite Nat.Div0.add_mod,H. reflexivity. Qed.
Lemma odd_ready d r h :
 RegA (dP d) -> 3<=h -> h mod 2=1 ->
 fourFund d r h -> fourFund d r (h+4) ->
 cycleReady d (anchor d r h) (keptAt d r h).
Proof.
 intros R H M A B.
 pose proof (proj1 (proj1 (proj1 A h ltac:(lia)))) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (odd_prices d r h H M A)|].
 rewrite <-anchor_step by (try exact (proj1 (proj2 D));lia).
 exact (conj (odd_prices d r (h+4) ltac:(lia) (odd_plus h M) B) (odd_rich _ _ _ R A)).
Qed.
