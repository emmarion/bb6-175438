From L3 Require lin3e229_hit lin3e251_deposit lin3e254_affine lin3e254_series lin3e267_law lin3e270_range lin3e271_full lin3e272_bounds lin3e272_gate lin3e272_lift lin3e272_residue lin3e38_lvl lin3e38_sz lin3e40_w3 lin3e40_w4 lin3e41_fin lin3e41_tow lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e38_sz lin3e38_lvl lin3e40_w3 lin3e40_w4 lin3e41_tow lin3e41_fin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e229_hit lin3e270_range lin3e254_series lin3e254_affine lin3e251_deposit lin3e271_full lin3e272_gate lin3e272_residue lin3e272_bounds lin3e272_lift.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourth_Y ka v :=
 hitValue (front4 ka) (fourth_out ka v)
    (Z.of_N (train_cost (front4 ka) v (shift4 ka 1 v))).
Definition frozenPass n h k Y :=
 0<=Y /\ 2*Y<=5*4^Z.of_nat n /\
 frozenGate n h (S h) k (Z.to_N Y mod 4^N.of_nat (S (S h)))=true.
Local Opaque target mZ c4h hitValue hitCost PL lin3e9_unit.KR lin3e39_link.scG.
Theorem fourth_pass ka v k :
 (3<=ka)%nat -> series4 ka v 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (target ka 1) ->
 frozenPass (contactWidth ka) (ka+9) k (fourth_Y ka v).
Proof.
 intros K H L. destruct (fourth_bounds ka v H) as (B & C & D & E & _).
 set (c:=shift4 ka 1 v) in *.
 assert (V:LvD (d4K ka 0 0 0)) by exact (lvg4_K ka K).
 pose proof (train_price _ v c V (proj1 B) C) as U.
 change (Z.of_N (train_cost (front4 ka) v c)=hitCost (front4 ka) v c) in U.
 assert (R:RegSz (front4 ka)) by (rewrite front_eq;exact (regPL ka _ K)).
 destruct (hit_band _ _ _ _ R B C D E) as [A G].
 unfold frozenPass,fourth_Y. fold c. rewrite U.
 rewrite <- (hit_closed _ _ _ _ R) in A,G. refine (conj A (conj G _)).
 apply (apply_lifts _ _ _ _ _ A L).
 pose proof (proj1 (proj1 (H 0%nat ltac:(lia)))) as T.
 pose proof (proj1 (proj1 (H 1%nat ltac:(lia)))) as W.
 change (v mod mZ (ka+9)=c4h ka) in T.
 change (c mod mZ (ka+9)=c4h ka) in W.
 rewrite c4h_eq in T,W.
 change (hitValue (sizeAt ka 1) (fourth_out ka v) (hitCost (sizeAt ka 1) v c)
    mod mZ (ka+9)=(5*target ka 1+19) mod mZ (ka+9)).
 exact (collision_residue ka 1 (ka+9) v c _ K (Hj9 ka K)
   ltac:(clear - K;pose proof (P3_ka ka K);lia) T W).
Qed.
