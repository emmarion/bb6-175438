From L3 Require lin3e35_kap lin3e653_find lin3e659_bound lin3e699_guard lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e35_kap lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e714_reserve lin3e714_train lin3e715_saved lin3e659_bound lin3e653_find lin3e699_guard lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Lemma tagged_train r P j h gs :
 (1<=r)%Z -> 128<=P -> j<>KV -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) j h q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) j h (q+length gs) 3 d.
Proof.
 intros R L J G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P j h q 3 s g R L ltac:(lia) J F X)
     as (u & E & V). rewrite T in V.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) V).
Qed.
Lemma older_count k q : 7<=k -> length (previousGaps k q)<=q/2.
Proof.
 intro K. rewrite (proj1 (saved_gaps k q K)). unfold wideMarker.
 exact (proj1 (boundary_spec _ (q/2))).
Qed.
Lemma last_small k : lastTurn k<=P0K k.
Proof. unfold lastTurn. exact (proj1 (boundary_spec _ (P0K k))). Qed.
Local Opaque lastTurn.
