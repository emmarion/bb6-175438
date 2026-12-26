From L3 Require lin3e229_hit lin3e257_budget lin3e257_exit lin3e257_gate lin3e257_peak lin3e259_shape lin3e271_full lin3e273_local lin3e274_return lin3e288_lifts lin3e288_reserve lin3e38_up lin3e40_lvg lin3e41_tow lin3e42_fast lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_exit lin3e257_budget.
Import ListNotations.
From L3 Require Import lin3e259_shape lin3e229_hit lin3e40_lvg lin3e273_local lin3e257_peak lin3e257_gate lin3e274_return lin3e271_full lin3e42_fast lin3e9_inv lin3e288_reserve lin3e288_lifts.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition valid_exit d x := x mod mZ (dh d)=dc d /\ 0<=x<=dM d.
Definition regular d := RegA (dP d) /\ (S (dh d)<=dP d)%nat /\ djc d=S (dh d).
Lemma max_width d : LvD d -> 4*dM d<=4^Z.of_nat (dP d).
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _). lia.
Qed.
Lemma valid_size d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 sizeTest d (r,brief s)<=dM d -> valid_exit d (sizeTest d (r,brief s)).
Proof.
 intros D H R. unfold sizeTest. cbn [fst snd]. rewrite marker_brief. intro T.
 pose proof (proj2 (scalar_room d s r D H R) T) as A.
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D (rsOf s) r 4096%N
    (proj1 H) R A (N.le_refl _)) as (_ & _ & _ & _ & _ & C & B & _).
 unfold valid_exit,outR. rewrite <- (scalar_exit _ _ _ D H R).
 rewrite (newLv_eq _ _ eq_refl). split;[exact C|].
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as U. lia.
Qed.
Local Opaque hitValue train_cost hitCost lin3e273_merge.gate lin3e230_cost.thirdGap.
Theorem four_funds d G a b c x :
 LvD d -> regular d -> gates d -> rich (dP d) G -> 0<=a ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 funds d x (train_cost (dP d) b c) (save (dP d) G a b).
Proof.
 intros D (R & W & J) F T A [B B0] [C C0] [_ X] H.
 pose proof (max_width d D) as U.
 pose proof (train_price d b c D (proj1 B0) (proj1 C0)) as L.
 destruct (hit_band (dP d) b c x (proj1 R) (conj (proj1 B0) H) (proj1 C0)
    ltac:(lia) ltac:(lia)) as [P Y].
 pose proof (apply_gates d _ J P F (residueY d b c x W B C)) as K.
 rewrite <- (hit_closed _ _ _ _ (proj1 R)),<-L in P,Y,K.
 split;[exact (conj P (conj Y K))|]. split.
 - exact (rich_gap _ G a b R T A ltac:(lia)).
 - exact (return_reserve _ _ _ _ R U (proj1 X) Y).
Qed.
