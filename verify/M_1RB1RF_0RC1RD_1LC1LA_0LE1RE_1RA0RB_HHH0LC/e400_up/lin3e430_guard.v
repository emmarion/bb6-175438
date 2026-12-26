From L3 Require lin3e229_hit lin3e257_budget lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e271_full lin3e288_class lin3e288_lifts lin3e289_part lin3e391_top lin3e412_range lin3e41_tow lin3e424_lifts lin3e425_guard lin3e425_visits lin3e429_limit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e258_scale lin3e289_part lin3e391_top lin3e288_class lin3e271_full lin3e412_range lin3e288_lifts lin3e424_lifts lin3e425_visits lin3e229_hit lin3e425_guard lin3e429_limit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma accepts_cleared d r j0 u :
 let f:=fun i=>sizeTest d (atR d i (r,cleared j0 u)) in
 let z:=jumpR d r (cleared j0 u) 3 in
 accepts d (fst z) (snd z)=accepts_train d (f 1%nat) (f 2%nat) (f 3%nat).
Proof.
 unfold jumpR. change (3 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers cleared localNext accepts accepts_train train_cost length].
 reflexivity.
Qed.
Local Opaque sizeTest lin3e257_gate.outR hitValue train_cost.
Lemma cleared_exit d r j0 u i :
 LvD d -> fixedClass d -> top_budget d r (cleared j0 u) 4 -> (i<=3)%nat ->
 valid_exit d (sizeTest d (atR d i (r,cleared j0 u))).
Proof.
 intros D K (N & M & s & E & H & F) I.
 assert (Z0:phaseR (brief s)=0%nat) by (rewrite E;reflexivity).
 rewrite <-E in N,M |- *.
 pose proof (earlier _ _ _ _ D N M) as U.
 destruct (partial_orbit d s r i D K H F (fun j B=>U j ltac:(lia)) ltac:(lia))
   as (t & a & T & J & Eq).
 specialize (U i ltac:(lia)). rewrite Eq in U |- *. exact (valid_size _ _ _ D T J U).
Qed.
Theorem cleared_ad d r i y :
 let z:=jumpR d r (cleared i y) 3 in
 LvD d -> fixedClass d -> regular d -> ad_gates d ->
 top_budget d r (cleared i y) 4 ->
 sizeTest d z<=dM d /\ accepts d (fst z) (snd z).
Proof.
 intros z D K (R & W & J) G T.
 pose proof (cleared_exit d r i y 3 D K T ltac:(lia)) as V.
 split;[exact (proj2 (proj2 V))|].
 unfold z. rewrite accepts_cleared.
 set (f:=fun k=>sizeTest d (atR d k (r,cleared i y))).
 destruct (cleared_exit d r i y 1 D K T ltac:(lia)) as [B [A _]].
 destruct (cleared_exit d r i y 2 D K T ltac:(lia)) as [C [U _]].
 pose proof (cleared_narrow d r i y D R T) as H. cbv zeta in H. rewrite cleared_slim in H.
 fold f in A,U,B,C,H.
 unfold accepts_train. apply (apply_ad d _ J (proj1 H) G).
 rewrite (train_price d _ _ D A U), hit_closed by exact (proj1 R).
 exact (residueY d _ _ _ W B C).
Qed.
