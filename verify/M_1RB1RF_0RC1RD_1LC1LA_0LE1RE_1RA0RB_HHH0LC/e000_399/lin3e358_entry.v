From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e197_bounds lin3e197_span lin3e91_chain lin3e197_guard lin3e91_sweep lin3e206_toll lin3e358_death lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition room_after m gd d :=
 let ka:=(S (S m)+2)%nat in let p:=P0K ka in
 forall k, (k<=4)%nat -> toll p (left_gap ka 0 k)+d<=Z.of_nat gd.
Lemma keep_room m c gd d :
 credit m+d<=Z.of_N (aO 1 c) ->
 Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) ->
 room_after m gd d.
Proof.
 intros A G k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (toll_ceiling _ _ (enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T.
 pose proof (proj1 (range0 m)) as E. unfold credit in A. fold ka p in A. fold p in T. change (0<=minGap m) in E. lia.
Qed.
Theorem enter_regular m P c d :
 0<=d -> swForm (SwO P 1 c) -> credit m+d<=Z.of_N (aO 1 c) ->
 exists gd, swCfg m (SwO P 1 c) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) /\ room_after m gd d.
Proof.
 intros H F A.
 destruct (reserve_death m P c F ltac:(lia)) as (gd & R & G & _).
 exists gd. exact (conj R (conj G (keep_room m c gd d A G))).
Qed.
Definition six_entry gd :=
 DthAt 3 (Fb1R 3) false gd (farS (FarO (N.to_nat 16411559))).
Lemma nonnegative_scale k : 0<=3*p4 k.
Proof. pose proof (four_pos k). lia. Qed.
